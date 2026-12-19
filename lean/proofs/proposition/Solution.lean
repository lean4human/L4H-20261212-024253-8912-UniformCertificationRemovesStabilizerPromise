import Target
import SixQubits

open Uniform

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply counterexample
  intro n hn
  dsimp only
  intro ψ hnψ hsψ hu ρ hp ht he
  exact h n hn ψ hnψ hsψ
    (fun φ hnφ hsφ hφ => hu φ hnφ hsφ ((data_iff _ _).mp hφ)) ρ hp ht
    ((data_iff _ _).mpr he)
