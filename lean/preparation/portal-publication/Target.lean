import Mathlib

open SimpleGraph

/-- In the distance power, distinct vertices are adjacent when their distance is at most k. -/
noncomputable def GridPowerConjecture.power {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ (k : ℕ∞)
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [G.edist_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- The least closure of S under ordinary zero forcing. -/
inductive GridPowerConjecture.Black {V : Type*} (G : SimpleGraph V) (S : Set V) : V → Prop
  | ofMem {v : V} : v ∈ S → Black G S v
  | force {u w : V} : Black G S u → G.Adj u w →
      (∀ x : V, G.Adj u x → x ≠ w → Black G S x) → Black G S w

/-- The minimum size of an initial set whose forcing closure includes every vertex. -/
noncomputable def GridPowerConjecture.zeroForcingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ ∀ v : V, GridPowerConjecture.Black G (S : Set V) v}

def wishpool_target_prop : Prop :=
  ∀ b k ell : ℕ, 1 ≤ b → 1 ≤ k → k + 1 ≤ ell →
    GridPowerConjecture.zeroForcingNumber (GridPowerConjecture.power (pathGraph b □ pathGraph ell) k) =
      b * k
