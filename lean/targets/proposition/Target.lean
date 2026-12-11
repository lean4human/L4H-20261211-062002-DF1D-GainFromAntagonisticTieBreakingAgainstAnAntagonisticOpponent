import Mathlib

/-- Each Boolean states whether its player uses antagonistic tie-breaking. The mover is first. -/
abbrev SubtractionTieBreaking.Convention := Bool × Bool

def SubtractionTieBreaking.FvF : SubtractionTieBreaking.Convention := (false, false)

def SubtractionTieBreaking.AvF : SubtractionTieBreaking.Convention := (true, false)

def SubtractionTieBreaking.FvA : SubtractionTieBreaking.Convention := (false, true)

def SubtractionTieBreaking.AvA : SubtractionTieBreaking.Convention := (true, true)

/-- After a move, exchange the roles of the players. -/
def SubtractionTieBreaking.dual (convention : SubtractionTieBreaking.Convention) : SubtractionTieBreaking.Convention := Prod.swap convention

private def SubtractionTieBreaking.choose (convention : SubtractionTieBreaking.Convention) (left right : Nat × Nat) : Nat × Nat :=
  if left.1 > right.1 then left
  else if left.1 < right.1 then right
  else if convention.1 then
    if left.2 ≤ right.2 then left else right
  else if right.2 ≤ left.2 then left else right

private def SubtractionTieBreaking.best (convention : SubtractionTieBreaking.Convention) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | first :: rest => if rest.isEmpty then first else SubtractionTieBreaking.choose convention first (SubtractionTieBreaking.best convention rest)

/-- The four outcome pairs at a single heap size. -/
private abbrev SubtractionTieBreaking.Row := ((Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat))

private def SubtractionTieBreaking.zeroRow : SubtractionTieBreaking.Row := (((0, 0), (0, 0)), ((0, 0), (0, 0)))

private def SubtractionTieBreaking.lookup : List SubtractionTieBreaking.Row → Nat → SubtractionTieBreaking.Row
  | [], _ => SubtractionTieBreaking.zeroRow
  | row :: _, 0 => row
  | _ :: rest, heap + 1 => SubtractionTieBreaking.lookup rest heap

private def SubtractionTieBreaking.readRow (row : SubtractionTieBreaking.Row) (convention : SubtractionTieBreaking.Convention) : Nat × Nat :=
  if convention.1 then (if convention.2 then row.2.2 else row.2.1)
  else (if convention.2 then row.1.2 else row.1.1)

private def SubtractionTieBreaking.readTable (table : List SubtractionTieBreaking.Row) (heap : Nat) (convention : SubtractionTieBreaking.Convention) : Nat × Nat :=
  SubtractionTieBreaking.readRow (SubtractionTieBreaking.lookup table heap) convention

private def SubtractionTieBreaking.legal (subtractions : List Nat) (heap : Nat) : List Nat :=
  subtractions.filter fun step => decide (0 < step ∧ step ≤ heap)

private def SubtractionTieBreaking.candidates (subtractions : List Nat) (heap : Nat) (convention : SubtractionTieBreaking.Convention)
    (previous : Nat → SubtractionTieBreaking.Convention → Nat × Nat) : List (Nat × Nat) :=
  (SubtractionTieBreaking.legal subtractions heap).map fun step =>
    let continuation := previous (heap - step) (SubtractionTieBreaking.dual convention)
    (continuation.2 + step, continuation.1)

private def SubtractionTieBreaking.nextRow (subtractions : List Nat) (heap : Nat) (table : List SubtractionTieBreaking.Row) : SubtractionTieBreaking.Row :=
  let entry := fun convention =>
    SubtractionTieBreaking.best convention (SubtractionTieBreaking.candidates subtractions heap convention (SubtractionTieBreaking.readTable table))
  ((entry SubtractionTieBreaking.FvF, entry SubtractionTieBreaking.FvA), (entry SubtractionTieBreaking.AvF, entry SubtractionTieBreaking.AvA))

private def SubtractionTieBreaking.tabulate (subtractions : List Nat) : Nat → List SubtractionTieBreaking.Row
  | 0 => []
  | heap + 1 => let previous := SubtractionTieBreaking.tabulate subtractions heap
    previous ++ [SubtractionTieBreaking.nextRow subtractions heap previous]

/-- The optimal cumulative payoffs of the mover and the other player. -/
def SubtractionTieBreaking.outcome (subtractions : List Nat) (convention : SubtractionTieBreaking.Convention) (heap : Nat) : Nat × Nat :=
  SubtractionTieBreaking.readTable (SubtractionTieBreaking.tabulate subtractions (heap + 1)) heap convention

/-- Problem Six proposes that switching to AvA never benefits the player who switches. -/
def wishpool_target_prop : Prop :=
  ∀ (subtractions : List Nat), subtractions ≠ [] → (∀ step ∈ subtractions, 0 < step) →
    subtractions.Nodup → ∀ heap : Nat,
      (SubtractionTieBreaking.outcome subtractions SubtractionTieBreaking.AvA heap).2 ≤
        (SubtractionTieBreaking.outcome subtractions SubtractionTieBreaking.AvF heap).2 ∧
      (SubtractionTieBreaking.outcome subtractions SubtractionTieBreaking.AvA heap).1 ≤
        (SubtractionTieBreaking.outcome subtractions SubtractionTieBreaking.FvA heap).1
