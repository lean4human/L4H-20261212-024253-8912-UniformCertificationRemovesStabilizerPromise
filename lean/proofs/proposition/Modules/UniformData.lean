import Target

-- Site-dependent scalar shifts share one eigenbasis. This gives all moments from uniform data.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev Bit := Fin 2
abbrev Q := Matrix Bit Bit ℂ
abbrev Bits (n : ℕ) := Fin n → Bit
abbrev State (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

variable {n : ℕ}

def rot (U : Q) : State n := fun a b => ∏ i, U (a i) (b i)
def prob (ρ : State n) (U : Q) (b : Bits n) : ℝ :=
  (((rot U : State n) * ρ * (rot U : State n)ᴴ) b b).re
def Data (ρ σ : State n) : Prop :=
  ∀ U : Q, U ∈ unitaryGroup Bit ℂ → ∀ b : Bits n, prob ρ U b = prob σ U b

def avg (ρ : State n) (A : Fin n → Q) : ℝ :=
  (∑ x, ∑ y, ρ x y * ∏ i, A i (y i) (x i)).re

def effect (U : Q) (b : Bit) : Q :=
  fun i j => star (U b i) * U b j

theorem prob_eq (ρ : State n) (U : Q) (b : Bits n) :
    prob ρ U b = avg ρ (fun i => effect U (b i)) := by
  unfold prob avg
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rot, star_prod, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [effect, prod_mul_distrib]
  ring

def measured (U : Q) (f : Bit → ℝ) : Q :=
  fun i j => ∑ b, (f b : ℂ) * effect U b i j

theorem measured_eq (ρ : State n) (U : Q) (f : Fin n → Bit → ℝ) :
    avg ρ (fun i => measured U (f i)) =
      ∑ b : Bits n, (∏ i, f i (b i)) * prob ρ U b := by
  have he (x y : Bits n) : (∏ i, measured U (f i) (y i) (x i)) =
      ∑ b : Bits n, (↑(∏ i, f i (b i)) : ℂ) * ∏ i, effect U (b i) (y i) (x i) := by
    unfold measured
    rw [Fintype.prod_sum (fun i b => (f i b : ℂ) * effect U b (y i) (x i))]
    simp only [prod_mul_distrib, Complex.ofReal_prod]
  simp_rw [prob_eq]
  unfold avg
  simp_rw [he, mul_sum, Complex.re_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_left_comm, Complex.re_ofReal_mul]

def shift (H : Q) (a : ℝ) : Q := H + (a : ℂ) • (1 : Q)

theorem diagonalize (H : Q) (hh : H.IsHermitian) :
    ∃ U ∈ unitaryGroup Bit ℂ, ∃ l : Bit → ℝ, ∀ a : ℝ,
      shift H a = measured U (fun b => l b + a) := by
  let V : Q := hh.eigenvectorUnitary.val
  have hv : V * star V = 1 := (Matrix.mem_unitaryGroup_iff.mp hh.eigenvectorUnitary.property)
  have hsp : H = V * diagonal (fun i => (hh.eigenvalues i : ℂ)) * star V := by
    exact hh.spectral_theorem
  refine ⟨star V, mem_unitaryGroup_iff.mpr ?_, hh.eigenvalues, ?_⟩
  · rw [star_star]
    exact mem_unitaryGroup_iff'.mp hh.eigenvectorUnitary.property
  intro a
  ext i j : 1
  change H i j + (a : ℂ) * (1 : Q) i j = _
  have hm (b c : Bit) : (star V) b c = star (V c b) := rfl
  conv_lhs => rw [hsp, ← hv]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, sum_ite_eq',
    sum_ite_eq, mem_univ, ite_true, hm, measured, effect, star_star, Complex.ofReal_add,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  ring

theorem data_shift {ρ σ : State n} (h : Data ρ σ) (H : Q) (hh : H.IsHermitian)
    (a : Fin n → ℝ) :
    avg ρ (fun i => shift H (a i)) = avg σ (fun i => shift H (a i)) := by
  obtain ⟨U, hu, l, he⟩ := diagonalize H hh
  simp_rw [he]
  rw [measured_eq ρ U (fun i b => l b + a i), measured_eq σ U (fun i b => l b + a i)]
  exact sum_congr rfl fun b _ => congrArg _ (h U hu b)

end
end Uniform

-- The exponents of the polynomial record identity positions and multiplicities of X, Y, Z.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {n : ℕ}
abbrev Label (n : ℕ) := Fin n ⊕ Fin 4
abbrev StringP (n : ℕ) := Fin n → Fin 4

def pauli : Fin 4 → Q :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

def label (i : Fin n) (a : Fin 4) : Label n :=
  if a = 0 then Sum.inl i else Sum.inr a

def tag (p : StringP n) : Label n →₀ ℕ := ∑ i, Finsupp.single (label i (p i)) 1

def coeffP (ρ : State n) (p : StringP n) := avg ρ (fun i => pauli (p i))

def grouped (ρ : State n) (s : Label n →₀ ℕ) :=
  ∑ p : StringP n, if tag p = s then coeffP ρ p else 0

open MvPolynomial

def poly (ρ : State n) : MvPolynomial (Label n) ℝ :=
  ∑ p : StringP n, monomial (tag p) (coeffP ρ p)

theorem poly_coeff (ρ : State n) (s : Label n →₀ ℕ) : (poly ρ).coeff s = grouped ρ s := by
  simp only [poly, coeff_sum, coeff_monomial, grouped]

theorem tag_eval (t : Label n → ℝ) (p : StringP n) (a : ℝ) :
    eval t (monomial (tag p) a) = a * ∏ i, t (label i (p i)) := by
  have he (S : Finset (Fin n)) :
      (monomial (∑ i ∈ S, Finsupp.single (label i (p i)) 1) (1 : ℝ)) =
      ∏ i ∈ S, (X (label i (p i)) : MvPolynomial (Label n) ℝ) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi, sum_insert hi, ← ih, X, monomial_mul_monomial, one_mul]
  have h : (monomial (tag p) a : MvPolynomial (Label n) ℝ) =
      C a * (monomial (tag p) 1) := by
    rw [C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [h, tag, he]
  simp

def combo (t : Label n → ℝ) (i : Fin n) : Q := fun y x =>
  ∑ a, (t (label i a) : ℂ) * pauli a y x

theorem poly_eval (ρ : State n) (t : Label n → ℝ) :
    eval t (poly ρ) = avg ρ (combo t) := by
  have he (x y : Bits n) :
      ∏ i, combo t i (y i) (x i) =
      ∑ p : StringP n, (↑(∏ i, t (label i (p i))) : ℂ) * ∏ i, pauli (p i) (y i) (x i) := by
    unfold combo
    rw [Fintype.prod_sum (fun i a => (t (label i a) : ℂ) * pauli a (y i) (x i))]
    simp only [prod_mul_distrib, Complex.ofReal_prod]
  unfold poly coeffP avg
  rw [map_sum]
  simp_rw [tag_eval, he, mul_sum, Complex.re_sum]
  conv_rhs =>
    arg 2
    ext x
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_left_comm (ρ x y), Complex.re_ofReal_mul, mul_comm]

def common (t : Label n → ℝ) : Q :=
  !![(t (.inr 3) : ℂ), (t (.inr 1) : ℂ) - (t (.inr 2) : ℂ) * Complex.I;
      (t (.inr 1) : ℂ) + (t (.inr 2) : ℂ) * Complex.I, -(t (.inr 3) : ℂ)]

theorem common_hermitian (t : Label n → ℝ) : (common t).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [common, sub_eq_add_neg]

theorem combo_shift (t : Label n → ℝ) (i : Fin n) :
    combo t i = shift (common t) (t (.inl i)) := by
  ext a b : 1
  fin_cases a <;> fin_cases b <;>
    norm_num [combo, label, pauli, shift, common, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem data_poly {ρ σ : State n} (h : Data ρ σ) : poly ρ = poly σ := by
  apply MvPolynomial.funext
  intro t
  rw [poly_eval, poly_eval]
  have he : combo t = (fun i => shift (common t) (t (.inl i))) := funext (combo_shift _)
  rw [he]
  exact data_shift h _ (common_hermitian _) _


def testPoint (U : Q) (b : Bits n) : Label n → ℝ :=
  let M := effect U 0
  Sum.elim (fun i => ((M 0 0).re + (M 1 1).re) / 2 - if b i = 0 then 0 else 1)
    ![0,(M 0 1).re,-(M 0 1).im,((M 0 0).re - (M 1 1).re)/2]

def outcomeSign (b : Bit) : ℝ := if b = 0 then 1 else -1

theorem test_effect (U : Q) (hu : U ∈ unitaryGroup Bit ℂ) (b : Bits n) (i : Fin n) :
    effect U (b i) = (outcomeSign (b i) : ℂ) • combo (testPoint U b) i := by
  have he : effect U 1 = (1 : Q) - effect U 0 := by
    apply eq_sub_of_add_eq
    ext x y : 1
    have hm := congrArg (fun A : Q => A x y) (mem_unitaryGroup_iff'.mp hu)
    change (Uᴴ * U) x y = _ at hm
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.add_apply, effect, add_comm] using hm
  rw [combo_shift]
  rcases (show b i = 0 ∨ b i = 1 from (by decide : ∀ z : Bit, z = 0 ∨ z = 1) (b i)) with h|h
  · rw [h]
    ext x y
    all_goals fin_cases x <;> fin_cases y <;> apply Complex.ext <;>
      norm_num [shift, common, testPoint, outcomeSign, h, effect, Matrix.one_apply,
        Complex.star_def] <;> ring
  · rw [h, he]
    ext x y
    all_goals fin_cases x <;> fin_cases y <;> apply Complex.ext <;>
      norm_num [shift, common, testPoint, outcomeSign, h, effect, Matrix.one_apply,
        Complex.star_def] <;> ring

theorem eval_prob (ρ : State n) (U : Q) (hu : U ∈ unitaryGroup Bit ℂ) (b : Bits n) :
    prob ρ U b = (∏ i, outcomeSign (b i)) * eval (testPoint U b) (poly ρ) := by
  rw [prob_eq, poly_eval]
  unfold avg
  rw [← Complex.re_ofReal_mul, Complex.ofReal_prod]
  congr 1
  simp_rw [test_effect U hu b, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem data_iff (ρ σ : State n) : Data ρ σ ↔ ∀ s, grouped ρ s = grouped σ s := by
  constructor
  · intro h s
    rw [← poly_coeff, ← poly_coeff, data_poly h]
  intro h U hu b
  have he : poly ρ = poly σ := by
    ext s
    rw [poly_coeff, poly_coeff, h]
  rw [eval_prob ρ U hu, eval_prob σ U hu, he]

end
end Uniform


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {n : ℕ}

theorem tag_left (p : StringP n) (i : Fin n) :
    tag p (.inl i) = if p i = 0 then 1 else 0 := by
  simp only [tag, Finsupp.finsetSum_apply]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · by_cases h : p i = 0 <;> simp [label, h]
  intro j _ h
  by_cases e : p j = 0 <;> simp [label, e, Ne.symm h]

theorem tag_right (p : StringP n) (a : Fin 4) :
    tag p (.inr a) = if a = 0 then 0 else (univ.filter fun i => p i = a).card := by
  simp only [tag, Finsupp.finsetSum_apply]
  by_cases h : a = 0
  · rw [ite_eq_left h]
    apply sum_eq_zero
    intro i _
    by_cases e : p i = 0 <;> simp [label, e, h]
  rw [ite_eq_right h]
  trans ∑ i, if p i = a then (1 : ℕ) else 0
  · apply sum_congr rfl
    intro i _
    by_cases e : p i = 0 <;> simp [label, e, Ne.symm h, eq_comm, Finsupp.single_apply]
  · simp

theorem tag_exact (p q : StringP n) : tag p = tag q ↔
    (∀ i, p i = 0 ↔ q i = 0) ∧
    (∀ a : Fin 4, a ≠ 0 → (univ.filter fun i => p i = a).card =
      (univ.filter fun i => q i = a).card) := by
  constructor
  · intro h
    constructor
    · intro i
      have e := congrArg (fun t : Label n →₀ ℕ => t (.inl i)) h
      simp only [tag_left] at e
      split_ifs at e <;> simp_all
    intro a ha
    have e := congrArg (fun t : Label n →₀ ℕ => t (.inr a)) h
    simpa [tag_right,ha] using e
  rintro ⟨hl,hr⟩
  ext (i|a)
  · simp [tag_left,hl]
  by_cases h : a = 0
  · simp [tag_right,h]
  simp [tag_right,h,hr a h]

def matchSums (ρ σ : State n) := ∀ s, grouped ρ s = grouped σ s

def finiteQuestion : Prop :=
  ∀ n : ℕ, 0 < n →
    let Bits := Fin n → Fin 2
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
    ∀ ψ : Bits → ℂ, normalized ψ → stabilizer ψ →
      (∀ φ : Bits → ℂ, normalized φ → stabilizer φ →
        matchSums (projector φ) (projector ψ) → projector φ = projector ψ) →
      ∀ ρ : Matrix Bits Bits ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
        matchSums ρ (projector ψ) → ρ = projector ψ

end
end Uniform
