import Mathlib

open scoped ComplexOrder in
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    let Bits := Fin n → Fin 2
    let pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
    let normalized : (Bits → ℂ) → Prop := fun v =>
      Finset.univ.sum (fun b : Bits => star (v b) * v b) = 1
    let projector : (Bits → ℂ) → Matrix Bits Bits ℂ := fun v a b =>
      v a * star (v b)
    let stabilizer : (Bits → ℂ) → Prop := fun v =>
      ∃ generators : Fin n → Matrix Bits Bits ℂ,
        (∀ i : Fin n, ∃ (negative : Bool) (factors : Fin n → Fin 4),
          generators i = (fun a b : Bits =>
            (if negative = true then (-1 : ℂ) else 1) *
              Finset.univ.prod (fun q : Fin n => pauli (factors q) (a q) (b q)))) ∧
        (∀ i j : Fin n, generators i * generators j = generators j * generators i) ∧
        (∀ i : Fin n, Matrix.mulVec (generators i) v = v) ∧
        (∀ w : Bits → ℂ, (∀ i : Fin n, Matrix.mulVec (generators i) w = w) →
          ∃ c : ℂ, w = (fun b => c * v b))
    let uniformProbability : Matrix Bits Bits ℂ → Matrix (Fin 2) (Fin 2) ℂ → Bits → ℝ :=
      fun ρ U b =>
        let rotation : Matrix Bits Bits ℂ := fun a c =>
          Finset.univ.prod (fun i : Fin n => U (a i) (c i))
        ((rotation * ρ * Matrix.conjTranspose rotation) b b).re
    let sameUniformData : Matrix Bits Bits ℂ → Matrix Bits Bits ℂ → Prop := fun ρ σ =>
      ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
        ∀ b : Bits, uniformProbability ρ U b = uniformProbability σ U b
    ∀ ψ : Bits → ℂ, normalized ψ → stabilizer ψ →
      (∀ φ : Bits → ℂ, normalized φ → stabilizer φ →
        sameUniformData (projector φ) (projector ψ) → projector φ = projector ψ) →
      ∀ ρ : Matrix Bits Bits ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
        sameUniformData ρ (projector ψ) → ρ = projector ψ
