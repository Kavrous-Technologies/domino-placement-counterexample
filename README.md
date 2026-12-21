# A counterexample to Conjecture B in Domino Placement

**Abstract.** A legal sequence of 26 dominoes on the integer lattice covers a
$5 \times 5$ square, disproving Conjecture B. Of the 52 occupied cells, 25 lie
in the square and 27 lie outside it. A second construction covers a square of
the same size on turn 29 and admits an infinite legal continuation. The Lean 4
formalization proves both results, including the completeness of the search
for alternative moves required by the forcing rule. **Conjecture A, which
concerns the shape of the entire occupied set, remains open.**

[Lean formalization](DominoProof/Domino.lean) ·
[Illustrated proof (PDF)](DominoProof/DominoProof.pdf) ·
[Replay and plotting script](plot_domino.py)

## 1. Background and conjectures

In an [earlier statement of the no-square problem](https://math.stackexchange.com/questions/5156879),
Contracter asked whether successive domino placements could ever produce
an exact square of side greater than two. The
[revised formulation of 11 December 2026](https://math.stackexchange.com/questions/5158273)
proposes a way to rule out large exact squares by forbidding even a small
square within the occupied region. We follow its rules and notation.

Let $S_n$ be the set of cells occupied after turn $n$, with $S_0 = \varnothing$.
For a cell $o \in \mathbb{Z}^2$ and a positive integer $k$, write

$$
Q_k(o) = o + \{0,1,\ldots,k-1\}^2.
$$

- **Conjecture A (exact square)** asserts that $S_n \ne Q_k(o)$ for every
  legal play, turn $n$, origin $o$, and $k \ge 3$.
- **Conjecture B (containment)** asserts that $Q_5(o) \nsubseteq S_n$ for
  every legal play, turn $n$, and origin $o$.

Each turn adds two previously empty cells. Thus an exact square would require
$k^2 = 2n$, ruling out odd $k$. Every square of even side $k \ge 6$ contains
a $5 \times 5$ square, so a proof of B would have settled those cases of A,
leaving $k=4$ to be treated separately. The counterexample rules out this
approach. It leaves the exact-square question unresolved.

## 2. Rules of play

Write cells as $(r,c)$, with rows increasing downward and columns increasing
to the right. Two cells are adjacent when their Manhattan distance is one.
An ordered move $d_n=(x_n,h_n)$ places a domino on two adjacent cells and
designates $h_n$ as the **highlighted cell**. The first domino and its
highlight may be chosen freely. On every later turn, both cells must be
unoccupied and $x_n$ must be adjacent to $h_{n-1}$. Such a move is
*admissible*.

Identify a $2 \times 2$ block by its upper-left cell $p$. The set of block
positions newly completed on turn $n$ is

$$
C_n = \{p \in \mathbb{Z}^2 \mid Q_2(p) \subseteq S_n
        \text{ and } Q_2(p) \nsubseteq S_{n-1}\}.
$$

Let $P_0=\varnothing$. Set $P_n=C_n$ when $C_n$ is nonempty and
$P_n=P_{n-1}$ otherwise. This remembers **all** blocks completed on the
most recent completing turn, even across several turns without a completion.

1. **Alignment (A).** If $P_{n-1}$ is nonempty, each $p \in C_n$ must have
   some $q \in P_{n-1}$ differing from $p$ in both row and column. The choice
   of $q$ may depend on $p$.
2. **Perpendicularity (P).** If $C_n$ is empty, the domino must be
   perpendicular to the preceding domino.
3. **Forcing (F).** Call an admissible move satisfying (A) and (P) *eligible*.
   If any eligible move would complete a block, the chosen move must also
   complete a block.

A move is legal if it is eligible and satisfies (F). For example, after
the opening domino $((2,5),(2,6))$, the vertical move $((2,7),(3,7))$
is eligible. It completes no block. The alternative $((3,6),(3,5))$
completes the block at $(2,5)$, so (F) excludes the vertical move.

## 3. A square in 26 turns

**Theorem 1.** There exists a legal finite play with $Q_5((0,0)) \subseteq S_{26}$.

The [ordered moves in Lean](DominoProof/Domino.lean#L239-L249) begin with
the opening domino and the completing move from Section 2. Figure 1 records
when each cell was occupied. Table 1 also identifies each highlighted endpoint.

<p align="center">
  <img src="DominoBoard.png" width="560" alt="Board after 26 moves. Rows 0 through 4 and columns 0 through 4 are full. The last domino occupies (4,3) and (3,3), and 27 occupied cells lie outside the outlined square.">
</p>

*Figure 1.* Output of [`plot_domino.py`](plot_domino.py) for the finite
counterexample. The outline encloses 23 cells occupied by turn 25 (teal)
and the two cells added on turn 26 (orange). Blue-gray cells lie outside
the square. Equal numbers identify the two halves of a domino.

<details>
<summary>Table 1. All 26 moves, newly completed blocks, and available completions</summary>

The last column counts eligible ordered moves that would complete at least
one block from the position before the indicated turn. A zero verifies that
forcing permits a move with an empty $C_n$. These counts come from the
Python replay. The Lean proof checks legality independently.

| Turn | Start $x_n$ | Highlight $h_n$ | New block positions $C_n$ | Completing moves |
| ---: | :--- | :--- | :--- | ---: |
| 1 | `(2, 5)` | `(2, 6)` | ∅ | — |
| 2 | `(3, 6)` | `(3, 5)` | `(2, 5)` | 2 |
| 3 | `(3, 4)` | `(4, 4)` | ∅ | 0 |
| 4 | `(4, 5)` | `(5, 5)` | `(3, 4)` | 2 |
| 5 | `(6, 5)` | `(6, 6)` | ∅ | 0 |
| 6 | `(7, 6)` | `(7, 5)` | `(6, 5)` | 2 |
| 7 | `(7, 4)` | `(8, 4)` | ∅ | 0 |
| 8 | `(8, 3)` | `(7, 3)` | `(7, 3)` | 2 |
| 9 | `(6, 3)` | `(6, 2)` | ∅ | 0 |
| 10 | `(7, 2)` | `(7, 1)` | `(6, 2)` | 2 |
| 11 | `(7, 0)` | `(6, 0)` | ∅ | 0 |
| 12 | `(5, 0)` | `(5, -1)` | ∅ | 0 |
| 13 | `(4, -1)` | `(4, 0)` | `(4, -1)` | 2 |
| 14 | `(4, 1)` | `(3, 1)` | ∅ | 0 |
| 15 | `(3, 0)` | `(2, 0)` | `(3, 0)` | 2 |
| 16 | `(1, 0)` | `(1, -1)` | ∅ | 0 |
| 17 | `(0, -1)` | `(0, 0)` | `(0, -1)` | 2 |
| 18 | `(0, 1)` | `(-1, 1)` | ∅ | 0 |
| 19 | `(-1, 2)` | `(0, 2)` | `(-1, 1)` | 2 |
| 20 | `(0, 3)` | `(0, 4)` | ∅ | 0 |
| 21 | `(1, 4)` | `(2, 4)` | `(2, 4)` | 2 |
| 22 | `(2, 3)` | `(1, 3)` | `(0, 3)`, `(1, 3)` | 1 |
| 23 | `(1, 2)` | `(1, 1)` | `(0, 0)`, `(0, 1)`, `(0, 2)` | 2 |
| 24 | `(2, 1)` | `(2, 2)` | `(1, 0)`, `(1, 1)`, `(1, 2)`, `(2, 0)` | 1 |
| 25 | `(3, 2)` | `(4, 2)` | `(2, 1)`, `(3, 1)` | 2 |
| 26 | `(4, 3)` | `(3, 3)` | `(2, 2)`, `(2, 3)`, `(3, 2)`, `(3, 3)` | 2 |

</details>

**Proof.** The verification in Section 4 establishes legality of the entire
sequence. To see how the last move succeeds, observe that after turn 25
the only vacancies in the outlined square are $(4,3)$ and $(3,3)$. The
highlight is $(4,2)$, so the ordered move $((4,3),(3,3))$ is admissible.
The two consecutive sets of block positions are

$$
P_{25}=C_{25}=\{(2,1),(3,1)\}, \qquad
C_{26}=\{(2,2),(2,3),(3,2),(3,3)\}.
$$

For each new block in row 2, choose $(3,1)$ as the witness to (A). For
each in row 3, choose $(2,1)$. In either case both coordinates differ.
No single remembered block would work for all four new blocks. Since the
move completes a block, (P) permits the two consecutive vertical dominoes
and (F) is satisfied. The move fills both vacancies, proving the inclusion. ∎

The figure also shows how a region of odd area can be covered. Ten dominoes
lie wholly inside the square. Five more, placed on turns 13, 16, 17, 18,
and 19, each contribute one cell inside and one outside. The replay finds
the first $5 \times 5$ square in this sequence on turn 26. Whether a shorter
play could do so is outside the scope of the proof.

## 4. Formal verification in Lean 4

### 4.1. A specification on the full lattice

The [specification](DominoProof/Domino.lean#L16-L75) represents a `Cell`
by `Int × Int` and a `Region` by a predicate `Cell → Prop`. A `State`
stores the occupied region (`occ`), the last ordered domino (`last`), and
the remembered block positions (`prior`). The predicate `fresh` expresses
membership in $C_n$. The transition `step` updates all three fields,
preserving `prior` exactly when no new block appears.

`Eligible` encodes admissibility, (A), and (P). The definition of `Legal`
then quantifies over **every ordered pair of lattice cells**.

```lean
def Legal (s : State) (d : Move) : Prop :=
  Eligible s d ∧ (∀ e : Move, Eligible s e → completes s e → completes s d)
```

`LegalFrom` applies this condition recursively to the moves following
the first domino. `Covered s o` quantifies over two indices of type
`Fin 5`, requiring occupancy at all 25 offsets from `o`. It places no
restriction on cells outside the square.

### 4.2. Why a finite computation suffices

The [checker](DominoProof/Domino.lean#L77-L121) represents occupied cells
and remembered positions by lists. `Check.lift` interprets list membership
as a predicate on the full lattice. Two geometric observations justify
the finite enumerations used by the checker.

1. **New blocks.** Every newly completed block contains at least one of
   the two new cells. A cell $(r,c)$ belongs to exactly four possible
   blocks, with upper-left cells $(r-i,c-j)$ for $i,j \in \{0,1\}$.
   `Check.batch` tests the resulting eight entries, which may include
   duplicates, for fullness after the move and failure of fullness before
   it. [`Check.mem_batch`](DominoProof/Domino.lean#L138-L164) proves that
   membership in this list is equivalent to `fresh`.
2. **Alternative moves.** There are four choices for a cell adjacent to
   the previous highlight and, for each such start, four choices for its
   neighbor. `Check.choices` enumerates these
   $4 \cdot 4=16$ ordered pairs before filtering.
   [`Check.choice_complete`](DominoProof/Domino.lean#L126-L136) proves
   that every admissible move occurs in the list. This includes moves
   extending beyond the rectangle in Figure 1.

[`Check.eligible_spec`](DominoProof/Domino.lean#L189-L204) proves that the
Boolean eligibility test agrees with the predicate `Eligible`. If the chosen
move completes a block, the implication in `Legal` holds immediately.
Otherwise the checker requires each of the 16 candidates either to complete
no block or to fail eligibility. Any eligible completing alternative would
occur in the list by `choice_complete` and contradict that test. This is the
key step in [`Check.legal_sound`](DominoProof/Domino.lean#L206-L216).

### 4.3. From one move to the theorem

`Check.lift_init` identifies the initial board with `start`, and
`Check.lift_next` proves that a checker update agrees with `step` after
lifting. Induction on the remaining list of moves gives two results.
[`Check.verify_sound`](DominoProof/Domino.lean#L218-L224) turns a successful
Boolean replay into a proof of `LegalFrom`. [`Check.lift_fold`](DominoProof/Domino.lean#L226-L230)
identifies the final board of that replay with the state obtained by
iterating `step`.

The [two concrete proofs](DominoProof/Domino.lean#L251-L259) use these
lemmas to reduce legality and coverage to finite computations.

```lean
theorem legal_rest : LegalFrom (start first) rest := by
  rw [← Check.lift_init]
  apply Check.verify_sound
  decide +kernel

theorem covered : Covered (rest.foldl step (start first)) (0,0) := by
  rw [← Check.lift_init, ← Check.lift_fold]
  unfold Covered Check.lift
  decide +kernel
```

Here [`decide +kernel`](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/)
uses Lean's kernel to evaluate the decision procedure for each goal.
Finally, [`Domino.not_conjectureB`](DominoProof/Domino.lean#L263-L265)
assumes Conjecture B and specializes it to `Short.first`, `Short.rest`,
and $(0,0)$. Adjacency of the first domino and `Short.legal_rest` supply
the hypotheses. The resulting denial of coverage contradicts `Short.covered`.

## 5. A counterexample along an infinite play

The 26-turn play ends with the highlight at $(3,3)$. All four neighbors
are occupied, so no further move is admissible. A separate construction
addresses the interpretation in which a play must continue indefinitely.

**Theorem 2.** There exists an infinite legal play with
$Q_5((7,-8)) \subseteq S_{29}$.

**Proof.** The [second move sequence](DominoProof/Domino.lean#L525-L570)
starts at $((11,-2),(11,-1))$. `Long.firstPart` proves legality through
turn 29, and `Long.square29` proves coverage of rows 7 through 11 and
columns $-8$ through $-4$. The 16 moves of `Long.exitPath`, verified by
`Long.secondPart`, bring the highlight to $(0,0)$ on turn 45.

At this point `Long.tip45` identifies the relevant part of the position
with the reference board `Tail.tip`. The last move is $((1,0),(0,0))$,
the remembered set is $P_{45}=\{(1,-1)\}$, and the occupied cells in
rows $r \le 3$ are

$$
\{(0,0),(1,-1),(1,0),(2,-1),(2,0),(2,1),(3,1)\}.
$$

The construction continues with a group of three moves.

| Turn | Start | Highlight |
| ---: | :--- | :--- |
| 46 | `(-1, 0)` | `(-1, -1)` |
| 47 | `(-1, -2)` | `(-2, -2)` |
| 48 | `(-2, -1)` | `(-3, -1)` |

To justify repeating these moves by translation, take the highlight at
the start of the group as the local origin. Before each move the highlight
has row at most zero. Hence every admissible alternative has both endpoints
in rows $r \le 2$. Any block it could complete meets a new cell and lies
entirely in rows $r \le 3$.

The relation [`Tail.Fits`](DominoProof/Domino.lean#L320-L323) requires
agreement under translation of the last domino, occupancy in rows
$r \le 3$, and the **entire** remembered set of block positions. The row
bound applies only to occupancy. [`Tail.Fits.legal`](DominoProof/Domino.lean#L416-L426)
transfers legality from the reference position to the actual board.
Crucially, it applies the same bound to every competing move, preserving (F).

[`Tail.pattern` and `Tail.repeats`](DominoProof/Domino.lean#L443-L464)
verify the three moves and show that the same local configuration reappears
with origin $(-3,-1)$. In particular, $P_{48}=\{(-2,-2)\}$ becomes
$\{(1,-1)\}$ in the new coordinates. Thus each successive group shifts
three rows up and one column left.

`Tail.progress` proves that each of the three phases has a
legal successor in the pattern. `Tail.forever` iterates this fact to obtain
an infinite continuation. Joining it to the finite prefix proves
[`Domino.infinite_counterexample`](DominoProof/Domino.lean#L574-L583).
The stream starts at index zero after the first domino, so `f 28` denotes
turn 29. Specializing the infinite version of B to this stream gives
[`Domino.not_infiniteConjectureB`](DominoProof/Domino.lean#L585-L590). ∎

## 6. Reproducing the results

### 6.1. Check the proof

The formalization imports only `Std`. To check it with Lean **4.37.1**,
run the following commands from the repository root.

```sh
lean --version
lean -j1 DominoProof/Domino.lean
```

The `-j1` option selects a single worker. The three `#print axioms`
commands in the source produced the following output on Lean 4.37.1.

```text
'Domino.not_conjectureB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domino.infinite_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domino.not_infiniteConjectureB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are propositional extensionality, classical choice, and the soundness
of quotient types. The proof has no dependency on Python, the plot, or the PDF.

### 6.2. Replay the finite witness

To reproduce Figure 1 with Python 3.9 or later and Matplotlib, pass the
Lean source explicitly so the script reads `Short.first` and `Short.rest`
directly.

```sh
python3 -m pip install matplotlib
python3 plot_domino.py DominoProof/Domino.lean --output DominoBoard.png
```

The script independently enumerates legal choices, checks each placement,
and searches the occupied cells for every filled $5 \times 5$ square after
each turn. The expected first occurrence is turn 26 at $(0,0)$, with
52 distinct occupied cells and 27 outside the square.

## Attribution

Contracter formulated the problem and both conjectures in
[Mathematics Stack Exchange question 5158273](https://math.stackexchange.com/questions/5158273),
11 December 2026. The counterexample was obtained with ChatGPT (GPT Astra 6.3).
