-- trureturing-ref: dd06a8dfa44d985b88bc969d27ca6029e9092e9c
import Target
import D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation

open SimpleGraph

private theorem black_iff {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) :
    GridPowerConjecture.Black G S v ↔
      D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree.Black G S v := by
  constructor
  · intro h
    induction h with
    | ofMem hv =>
        constructor!
        exact hv
    | force _ huw _ hu hother => exact .force hu huw hother
  · intro h
    induction h
    · exact .ofMem ‹_›
    · exact .force ‹_› ‹_› ‹_›

private theorem zeroForcingNumber_eq {V : Type*} (G : SimpleGraph V) :
    GridPowerConjecture.zeroForcingNumber G =
      D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree.zeroForcingNumber G := by
  unfold GridPowerConjecture.zeroForcingNumber
    D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree.zeroForcingNumber
    D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree.IsZeroForcing
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, black_iff]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation.result
  intro b k ell hb hk hell
  rw [← zeroForcingNumber_eq]
  exact h b k ell hb hk hell
