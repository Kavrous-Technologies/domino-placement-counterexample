#!/usr/bin/env python3
"""Replay the 26-move witness, check its legality and plot the filled square.

Requires Python 3.9+ and Matplotlib (python -m pip install matplotlib).
Run "python plot_domino.py" for the embedded witness or supply a source file:
    python plot_domino.py Domino.lean
    python plot_domino.py DominoProof.zip --output board.png --show

Coordinates are (row, column). In each move the second cell is highlighted.
"""
import argparse
import ast
import re
from pathlib import Path
from zipfile import ZipFile

# Copy of Domino.Short.first followed by Domino.Short.rest for standalone use.
MOVES = [
    ((2, 5), (2, 6)), ((3, 6), (3, 5)), ((3, 4), (4, 4)),
    ((4, 5), (5, 5)), ((6, 5), (6, 6)), ((7, 6), (7, 5)),
    ((7, 4), (8, 4)), ((8, 3), (7, 3)), ((6, 3), (6, 2)),
    ((7, 2), (7, 1)), ((7, 0), (6, 0)), ((5, 0), (5, -1)),
    ((4, -1), (4, 0)), ((4, 1), (3, 1)), ((3, 0), (2, 0)),
    ((1, 0), (1, -1)), ((0, -1), (0, 0)), ((0, 1), (-1, 1)),
    ((-1, 2), (0, 2)), ((0, 3), (0, 4)), ((1, 4), (2, 4)),
    ((2, 3), (1, 3)), ((1, 2), (1, 1)), ((2, 1), (2, 2)),
    ((3, 2), (4, 2)), ((4, 3), (3, 3)),
]


def read_moves(source):
    if source is None:
        return MOVES
    if source.suffix.lower() == ".zip":
        with ZipFile(source) as z:
            code = z.read("Domino.lean").decode("utf-8")
    else:
        code = source.read_text(encoding="utf-8")
    section = code.split("namespace Short", 1)[1].split("end Short", 1)[0]
    first = re.search(r"def first\s*:\s*Move\s*:=\s*([^\n]+)", section)
    rest = re.search(r"def rest\s*:\s*List Move\s*:=\s*(\[.*?\])", section, re.S)
    if not first or not rest:
        raise ValueError("Could not read the two move definitions in Domino.Short.")
    return [ast.literal_eval(first[1]), *ast.literal_eval(rest[1])]


def neighbors(cell):
    r, c = cell
    return {(r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)}


def square(origin, size):
    r, c = origin
    return {(r + i, c + j) for i in range(size) for j in range(size)}


def filled(cells, size):
    # The upper-left cell of any filled square must itself be occupied.
    return {p for p in cells if square(p, size) <= cells}


def horizontal(move):
    return move[0][0] == move[1][0]


def legal_choices(occupied, previous, remembered):
    """Enumerate legal ordered pairs with no restriction to the plot window."""
    old_blocks = filled(occupied, 2)
    eligible = {}
    for x in neighbors(previous[1]) - occupied:
        for h in neighbors(x) - occupied:
            new = filled(occupied | {x, h}, 2) - old_blocks
            if remembered and any(
                not any(r != u and c != v for u, v in remembered) for r, c in new
            ):
                continue
            if not new and horizontal((x, h)) == horizontal(previous):
                continue
            eligible[x, h] = new
    # If an eligible move completes a block, discard every noncompleting move.
    completing = {m: b for m, b in eligible.items() if b}
    return completing or eligible


def replay(moves):
    board = {}  # map every occupied cell to its turn number
    remembered = set()
    first_hit = None
    for n, move in enumerate(moves, 1):
        x, h = move
        if n == 1:
            if h not in neighbors(x):
                raise ValueError("The first domino is disconnected.")
        else:
            options = legal_choices(set(board), moves[n - 2], remembered)
            if move not in options:
                raise ValueError(f"Illegal move on turn {n}: {move}")
            if options[move]:
                remembered = options[move]
        board[x] = board[h] = n
        hits = filled(set(board), 5)
        if hits and first_hit is None:
            first_hit = (n, sorted(hits))
    if first_hit is None:
        raise ValueError("No 5 x 5 square anywhere in this play.")
    return board, first_hit


def plot(board, hit, origin, output, show):
    import matplotlib
    if not show:
        matplotlib.use("Agg")
    from matplotlib import pyplot as plt
    from matplotlib.patches import Rectangle

    target = square(origin, 5)
    rows, cols = zip(*board)
    lo, hi = min(rows), max(rows)
    left, right = min(cols), max(cols)
    r0, c0 = origin
    ink = "#142E40"
    teal, orange, outside = "#08776F", "#FFB551", "#D8E4ED"
    fig = plt.figure(figsize=(7.0, 9.4), facecolor="white")
    ax = fig.add_axes([.111, .095, .802, .746])
    ax.set_xlim(left - .54, right + .54)
    ax.set_ylim(hi + .54, lo - .54)  # rows increase downward
    ax.set_aspect("equal")
    ax.set_axis_off()
    for r in range(lo, hi + 1):
        for c in range(left, right + 1):
            p = r, c
            n = board.get(p)
            color = "#F4F7F9"
            if n is not None:
                color = outside if p not in target else orange if n == hit else teal
            ax.add_patch(Rectangle((c - .49, r - .49), .98, .98, fc=color,
                                   ec="white", lw=1.1))
            if n is not None:
                ax.text(c, r, str(n), fontsize=15, weight="bold",
                        color="white" if color == teal else ink,
                        ha="center", va="center")
    ax.add_patch(Rectangle((c0 - .5, r0 - .5), 5, 5, lw=2.8, fc="none", ec=ink))
    for r in range(lo, hi + 1):
        ax.text(left - .83, r, str(r), ha="center", va="center",
                color=ink, fontsize=11)
    for c in range(left, right + 1):
        ax.text(c, lo - .82, str(c), ha="center", va="center",
                color=ink, fontsize=11)
    fig.text(.51, .963, f"Turn {hit} completes the 5 × 5 square", ha="center",
             fontsize=19, weight="bold", color=ink)
    fig.text(.51, .929, "Each number marks the turn that filled that cell.",
             ha="center", fontsize=12, color="#445D70")
    fig.text(.51, .894, "COLUMN", ha="center", fontsize=9, weight="bold", color=ink)
    fig.text(.026, .47, "ROW", ha="center", va="center", rotation=90,
             fontsize=9, weight="bold", color=ink)
    earlier = sum(board[p] < hit for p in target)
    for x, color, label in [
        (.112, teal, f"{earlier} already filled"),
        (.398, orange, f"{25 - earlier} on turn {hit}"),
        (.659, outside, f"{len(board) - 25} outside"),
    ]:
        fig.add_artist(Rectangle((x, .042), .027, .020, transform=fig.transFigure,
                                 ec="none", fc=color))
        fig.text(x + .039, .052, label, va="center", fontsize=11, color=ink)
    fig.savefig(output, dpi=200, facecolor="white")
    if show:
        plt.show()
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?", help="Domino.lean or DominoProof.zip")
    parser.add_argument("--output", type=Path, default=Path("DominoBoard.png"))
    parser.add_argument("--show", action="store_true", help="Open an interactive plot window")
    args = parser.parse_args()
    moves = read_moves(args.source)
    board, (hit, origins) = replay(moves)
    print(f"Verified {len(moves)} legal moves covering {len(board)} distinct cells.")
    print(f"First 5 x 5 square in this play on turn {hit}. Upper-left cells: {origins}")
    if len(moves) != 26 or hit != 26 or (0, 0) not in origins:
        raise ValueError("The source does not match the claimed 26-turn result.")
    target = square((0, 0), 5)
    missing = target - set(board)
    print(f"Turn 25 empty cells in the square: {sorted(p for p in target if board[p] > 25)}")
    print(f"Turn 26 coverage: {len(target) - len(missing)}/25. Empty cells: {sorted(missing)}")
    print(f"Outside the square: {len(set(board) - target)} occupied cells.")
    plot(board, hit, (0, 0), args.output, args.show)
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()
