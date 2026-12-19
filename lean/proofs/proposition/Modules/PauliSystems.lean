import UniformData

-- Digits 0, 1, 2, 3 stand for I, X, Y, Z. Phases are powers of i.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev W := StringP 6
abbrev M := State 6
abbrev V := Bits 6 → ℂ
def P (p : W) : M := fun a b => ∏ j, pauli (p j) (a j) (b j)

def digit (a b : Fin 4) : Fin 4 := Fin.ofNat 4 (a.val ^^^ b.val)
def step (a b : Fin 4) : ℕ :=
  if a = 0 ∨ b = 0 ∨ a = b then 0 else if a.val % 3 + 1 = b.val then 1 else 3
def combine (p q : W) : W := fun i => digit (p i) (q i)
def phase (p q : W) : ℕ :=
  step (p 0) (q 0) + step (p 1) (q 1) + step (p 2) (q 2) +
  step (p 3) (q 3) + step (p 4) (q 4) + step (p 5) (q 5)
def root (a : ℕ) : ℂ := Complex.I ^ a

theorem root_mod (a : ℕ) : root (a % 4) = root a := by
  unfold root
  conv_rhs => rw [← Nat.mod_add_div a 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

theorem local_mul (a b : Fin 4) : pauli a * pauli b =
    root (step a b) • pauli (digit a b) := by
  fin_cases a <;> fin_cases b <;>
    ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli, root, step, digit, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.ofNat, Complex.I_sq, pow_succ, Complex.I_mul_I]

theorem P_mul (p q : W) : P p * P q = root (phase p q) • P (combine p q) := by
  ext a b : 1
  rw [Matrix.mul_apply]
  simp only [P, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => pauli (p i) (a i) j * pauli (q i) j (b i))]
  simp only [← Matrix.mul_apply, local_mul, Matrix.smul_apply, smul_eq_mul,
    prod_mul_distrib]
  congr 1
  simp [root, phase, Fin.prod_univ_succ, pow_add, mul_assoc]

theorem P_star (p : W) : (P p)ᴴ = P p := by
  have h (a : Fin 4) (i j : Bit) : star (pauli a j i) = pauli a i j := by
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]
  ext i j : 1
  simp [P, star_prod, h]

theorem P_zero : P 0 = 1 := by
  have hi : pauli 0 = 1 := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp [pauli]
  ext i j : 1
  rw [Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp [P, hi]
  rw [ite_eq_right h]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ k) (by simp [hi, hk])

theorem P_sq (p : W) : P p * P p = 1 := by
  have hd : combine p p = 0 := funext fun i => (by decide : ∀ a, digit a a = 0) (p i)
  simp [P_mul, hd, P_zero, phase, step, root]

theorem P_comm (p q : W) :
    if phase p q % 2 = 0 then P p * P q = P q * P p else P p * P q = -(P q * P p) := by
  have hc : combine p q = combine q p :=
    funext fun i => (by decide : ∀ a b, digit a b = digit b a) (p i) (q i)
  have h (i : Fin 6) : (step (p i) (q i) + step (q i) (p i)) % 4 = 0 :=
    (by decide : ∀ a b, (step a b + step b a) % 4 = 0) _ _
  have hz : (phase p q + phase q p) % 4 = 0 := by
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    unfold phase
    omega
  rw [P_mul, P_mul, hc, ← root_mod, ← root_mod (phase q p)]
  split
  · rw [show phase p q % 4 = phase q p % 4 by omega]
  rcases (show phase p q % 4 = 1 ∧ phase q p % 4 = 3 ∨
               phase p q % 4 = 3 ∧ phase q p % 4 = 1 by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
    rw [a,b] <;> norm_num [root, pow_succ, Complex.I_mul_I, neg_smul]

theorem P_trace (p : W) : (P p).trace = if p = 0 then 64 else 0 := by
  split
  · subst p
    rw [P_zero, Matrix.trace_one]
    norm_num [Bits, Bit, Fintype.card_fun]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change p i ≠ 0 at hi
    change (∑ b : Bits 6, ∏ i, pauli (p i) (b i) (b i)) = 0
    rw [← Fintype.prod_sum (fun i j => pauli (p i) j j)]
    apply prod_eq_zero (mem_univ i)
    generalize p i = a at *
    fin_cases a <;> simp_all [pauli,Fin.sum_univ_two]

theorem coeff_trace (ρ : M) (p : W) : coeffP ρ p = (ρ * P p).trace.re := by
  simp only [coeffP, avg, trace, diag_apply, Matrix.mul_apply, P]

theorem coeff_P (p q : W) : (P p * P q).trace = if p = q then 64 else 0 := by
  split
  · subst p
    rw [P_sq, Matrix.trace_one]
    norm_num [Bits, Bit,Fintype.card_fun]
  next h =>
    have hne : combine p q ≠ 0 := by
      intro e
      exact h (funext fun i => (by decide : ∀ a b, digit a b = 0 → a = b) _ _ (congrFun e i))
    rw [P_mul, trace_smul, P_trace, ite_eq_right hne, smul_zero]

end
end Uniform

-- A Pauli either preserves the common fixed line or anticommutes with some generator.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

def R (v : V) := vecMulVec v (star v)
def Normal (v : V) : Prop := star v ⬝ᵥ v = 1
def signed (b : Bool) (p : W) : M := (if b then (-1 : ℂ) else 1) • P p
def Stable (v : V) : Prop :=
  ∃ G : Fin 6 → M, (∀ i, ∃ b p, G i = signed b p) ∧
    (∀ i j, G i * G j = G j * G i) ∧ (∀ i, G i *ᵥ v = v) ∧
    ∀ w, (∀ i, G i *ᵥ w = w) → ∃ c : ℂ, w = c • v

theorem Normal.ne {v : V} (h : Normal v) : v ≠ 0 := by
  rintro rfl
  simp [Normal] at h

theorem Normal.tr {v : V} (h : Normal v) : (R v).trace = 1 := by
  rw [R, trace_vecMulVec, dotProduct_comm]
  exact h

theorem self_R (v : V) : (R v)ᴴ = R v := by
  ext i j : 1
  simp [R,vecMulVec,mul_comm]

theorem fixed_R {v : V} {A : M} (h : A *ᵥ v = v) : A * R v = R v := by
  rw [R, mul_vecMulVec, h]

theorem fixed_right {v : V} {A : M} (h : A *ᵥ v = v) (hs : Aᴴ = A) : R v * A = R v := by
  have e := congrArg Matrix.conjTranspose (fixed_R h)
  rwa [conjTranspose_mul, self_R,hs] at e

theorem fixed_comm {v : V} (hv : Normal v) {b d : Bool} {p q : W}
    (hp : signed b p *ᵥ v = v) (hq : signed d q *ᵥ v = v) : phase p q % 2 = 0 := by
  by_contra h
  have e := P_comm p q
  rw [ite_eq_right h] at e
  have he : signed b p * signed d q = -(signed d q * signed b p) := by
    simp only [signed, smul_mul_assoc, mul_smul_comm,e,smul_neg]
    rw [smul_comm]
  have ht := congrArg (fun A : M => A *ᵥ v) he
  simp only [neg_mulVec, ← mulVec_mulVec,hq,hp] at ht
  apply hv.ne
  funext i
  have h' : v i = -v i := congrFun ht i
  change v i = 0
  linear_combination h' / 2

theorem eigen_coeff {v : V} (hv : Normal v) {p : W} {c : ℂ}
    (h : P p *ᵥ v = c • v) : coeffP (R v) p = c.re := by
  rw [coeff_trace,trace_mul_comm,R,mul_vecMulVec,h,trace_vecMulVec,
    smul_dotProduct,dotProduct_comm, show star v ⬝ᵥ v = 1 from hv, smul_eq_mul,mul_one]

theorem alternatives {v : V} (hv : Normal v) (hs : Stable v) (p : W) :
    coeffP (R v) p = 0 ∨
    (coeffP (R v) p = 1 ∧ signed false p *ᵥ v = v) ∨
    (coeffP (R v) p = -1 ∧ signed true p *ᵥ v = v) := by
  obtain ⟨G,hG,_,hf,hu⟩ := hs
  by_cases hc : ∀ i, G i * P p = P p * G i
  · obtain ⟨c,e⟩ := hu (P p *ᵥ v) (fun i => by
      rw [mulVec_mulVec,hc,← mulVec_mulVec,hf])
    have hcc : (c*c-1) • v = 0 := by
      have ht : v = c • c • v := calc
        _ = P p *ᵥ P p *ᵥ v := by rw [mulVec_mulVec,P_sq,one_mulVec]
        _ = _ := by rw [e,mulVec_smul,e]
      rw [sub_smul,mul_smul,one_smul,← ht,sub_self]
    have hc' := (smul_eq_zero.mp hcc).resolve_right hv.ne
    rw [sub_eq_zero] at hc'
    have hor : c = 1 ∨ c = -1 := by
      exact sq_eq_one_iff.mp (by rw [sq,hc'])
    rcases hor with rfl|rfl
    · right
      left
      simp [signed,eigen_coeff hv e,e]
    · right
      right
      simp [signed,eigen_coeff hv e,neg_mulVec,e]
  left
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  obtain ⟨b,q,hq⟩ := hG i
  have he : G i * P p = -(P p * G i) := by
    have ht := P_comm q p
    split at ht
    · exact (hi (by rw [hq,signed,smul_mul_assoc,ht,mul_smul_comm])).elim
    rw [hq,signed,smul_mul_assoc,ht,mul_smul_comm,smul_neg]
  have hg : (G i)ᴴ = G i := by
    rw [hq]
    cases b <;> simp [signed,P_star]
  have ht : (R v * P p).trace = -(R v * P p).trace := calc
    _ = (R v * (G i * P p)).trace := by rw [← Matrix.mul_assoc,fixed_right (hf i) hg]
    _ = _ := by
      rw [he, mul_neg,trace_neg,← Matrix.mul_assoc,trace_mul_cycle,fixed_R (hf i)]
  rw [coeff_trace,show (R v * P p).trace = 0 by linear_combination ht / 2,Complex.zero_re]

theorem select_word {v : V} (hv : Normal v) (hs : Stable v) (t : Label 6 →₀ ℕ) (b : Bool)
    (h : 0 < (if b then -1 else 1) * grouped (R v) t) :
    ∃ p, tag p = t ∧ signed b p *ᵥ v = v := by
  by_contra! hn
  apply (not_le.mpr h)
  rw [grouped,mul_sum]
  apply sum_nonpos
  intro p _
  by_cases ht : tag p = t
  · rw [ite_eq_left ht]
    have hm := hn p ht
    rcases alternatives hv hs p with e|⟨e,hp⟩|⟨e,hp⟩ <;>
      cases b <;> norm_num [e] at * <;> contradiction
  simp [ht]

end
end Uniform

-- The product of the six positive eigenspace projections will have trace one.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev Letter := Bool × W
def mat (a : Letter) := signed a.1 a.2
def related (a b : Letter) := phase a.2 b.2 % 2 = 0

theorem mat_sq (a : Letter) : mat a * mat a = 1 := by
  rcases a with ⟨b,p⟩
  cases b <;> simp [mat,signed,P_sq]

theorem mat_star (a : Letter) : (mat a)ᴴ = mat a := by
  rcases a with ⟨b,p⟩
  cases b <;> simp [mat,signed,P_star]

theorem mat_comm {a b : Letter} (h : related a b) : mat a * mat b = mat b * mat a := by
  have e := P_comm a.2 b.2
  unfold related at h
  rw [ite_eq_left h] at e
  simp only [mat,signed,smul_mul_assoc,mul_smul_comm,e]
  rw [smul_comm]

def total : List Letter → M
  | [] => 1
  | a :: l => (1 + mat a) * total l

theorem total_comm (a : Letter) (l : List Letter) (h : ∀ b ∈ l, related a b) :
    mat a * total l = total l * mat a := by
  induction l with
  | nil => simp [total]
  | cons b l ih =>
    simp only [List.forall_mem_cons] at h
    rw [total, ← Matrix.mul_assoc, mul_add,mul_one,mat_comm h.1,
      add_mul,Matrix.mul_assoc (mat b), ih h.2, Matrix.mul_assoc (1 + mat b),
      add_mul,one_mul]

theorem total_star (l : List Letter) (h : l.Pairwise related) : (total l)ᴴ = total l := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [total,conjTranspose_mul,conjTranspose_add,conjTranspose_one,mat_star,ih h.2,
      mul_add,add_mul,one_mul,mul_one,total_comm a l h.1]

theorem total_on (l : List Letter) {w : V} (h : ∀ a ∈ l, mat a *ᵥ w = w) :
    total l *ᵥ w = (2 : ℂ)^l.length • w := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [total,← mulVec_mulVec,ih h.2,mulVec_smul,add_mulVec,one_mulVec,h.1,
      List.length_cons,pow_succ,mul_smul,two_smul]

theorem total_fixed (l : List Letter) (h : l.Pairwise related) (w : V) :
    ∀ a ∈ l, mat a *ᵥ (total l *ᵥ w) = total l *ᵥ w := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.pairwise_cons] at h
    intro a ha
    rw [total, ← mulVec_mulVec,add_mulVec,one_mulVec,mulVec_add,mulVec_mulVec _ (mat a) (mat b)]
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [mat_sq,one_mulVec,add_comm]
    rw [← mat_comm (h.1 a ha), ← mulVec_mulVec, ih h.2 a ha]

def proj (l : List Letter) : M := (64 : ℂ)⁻¹ • total l

theorem proj_on (l : List Letter) (hl : l.length = 6) {w : V}
    (h : ∀ a ∈ l, mat a *ᵥ w = w) : proj l *ᵥ w = w := by
  rw [proj,smul_mulVec,total_on l h,hl,smul_smul]
  norm_num

theorem normal_scale {v : V} (h : v ≠ 0) : ∃ c : ℂ, Normal (c • v) := by
  let d := ∑ i, Complex.normSq (v i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hd : 0 < d := sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩
  have he : star v ⬝ᵥ v = (d : ℂ) := by
    simp [dotProduct,d,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  refine ⟨((Real.sqrt d : ℂ))⁻¹,?_⟩
  rw [Normal,star_smul,smul_dotProduct,dotProduct_smul,he]
  simp only [star_inv₀, Complex.star_def,Complex.conj_ofReal, smul_eq_mul]
  have he' : (Real.sqrt d : ℂ)^2 = d := by exact_mod_cast Real.sq_sqrt hd.le
  have hp : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  rw [← he']
  field_simp

theorem recover {l : List Letter} (hl : l.length = 6) (hc : l.Pairwise related)
    (ht : (proj l).trace = 1) {v : V} (hv : Normal v) (hf : ∀ a ∈ l, mat a *ᵥ v = v) :
    R v = proj l := by
  have he : (proj l)ᴴ = proj l := by simp [proj,total_star l hc]
  have hh := proj_on l hl hf
  have hi : proj l * proj l = proj l := by
    ext i j : 1
    change (proj l *ᵥ (proj l).col j) i = _
    have hh' : ∀ a ∈ l, mat a *ᵥ (proj l).col j = (proj l).col j := by
      have hj : (proj l).col j = proj l *ᵥ Pi.single j 1 := by
        simp [Matrix.mulVec_single]
      rw [hj,proj,smul_mulVec]
      intro a ha
      rw [mulVec_smul,total_fixed l hc _ a ha]
    rw [proj_on l hl hh']
    rfl
  have hr : R v * R v = R v := by
    rw [R,vecMulVec_mul_vecMulVec,show star v ⬝ᵥ v = 1 from hv,one_smul]
  have hp := Matrix.posSemidef_conjTranspose_mul_self (proj l - R v)
  rw [conjTranspose_sub,he,self_R,sub_mul,mul_sub,mul_sub,hi,hr,fixed_R hh,
    fixed_right hh he,sub_self,sub_zero] at hp
  exact (sub_eq_zero.mp (hp.trace_eq_zero_iff.mp (by rw [trace_sub,ht,hv.tr,sub_self]))).symm

theorem produce (l : List Letter) (hl : l.length = 6) (hc : l.Pairwise related)
    (ht : (proj l).trace = 1) : ∃ v, Normal v ∧ Stable v ∧ R v = proj l := by
  have hn : proj l ≠ 0 := by intro h; simp [h] at ht
  obtain ⟨i,j,hij⟩ : ∃ i j, proj l i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  let u := proj l *ᵥ Pi.single j 1
  have hu : u ≠ 0 := by
    intro h
    apply hij
    simpa [u,Matrix.mulVec_single] using congrFun h i
  obtain ⟨c,hv⟩ := normal_scale hu
  have hf (a) (ha : a ∈ l) : mat a *ᵥ (c • u) = c • u := by
    simp only [u,proj,smul_mulVec,mulVec_smul,total_fixed l hc _ a ha]
  have hr := recover hl hc ht hv hf
  refine ⟨c • u,hv,?_,hr⟩
  let f : Fin 6 → Letter := fun k => l.get (Fin.cast hl.symm k)
  have mem (k) : f k ∈ l := List.get_mem _ _
  refine ⟨fun k => mat (f k),fun k => ⟨(f k).1,(f k).2,rfl⟩,?_,fun k => hf _ (mem k),?_⟩
  · intro k m
    rcases lt_trichotomy k m with h|h|h
    · exact mat_comm ((List.pairwise_iff_get.mp hc) _ _ h)
    · rw [h]
    exact (mat_comm ((List.pairwise_iff_get.mp hc) _ _ h)).symm
  intro w hw
  have ha (a) (ha : a ∈ l) : mat a *ᵥ w = w := by
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
    exact hw (Fin.cast hl k)
  have e := (proj_on l hl ha).symm
  rw [← hr,R] at e
  exact ⟨star (c • u) ⬝ᵥ w, e.trans (by ext k; simp [mulVec, vecMulVec, dotProduct, mul_sum, mul_assoc,mul_comm,mul_left_comm])⟩

end
end Uniform

-- Enumerate the support-compatible words and retain commuting choices at each step.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev D := Fin 4
def cnt (p : W) (a : D) : ℕ :=
  (if p 0 = a then 1 else 0) + (if p 1 = a then 1 else 0) +
  (if p 2 = a then 1 else 0) + (if p 3 = a then 1 else 0) +
  (if p 4 = a then 1 else 0) + (if p 5 = a then 1 else 0)

abbrev Key := Bool × Bool × Bool × Bool × Bool × Bool × ℕ × ℕ × ℕ

def code (p : W) : Key :=
  (p 0 == 0,p 1 == 0,p 2 == 0,p 3 == 0,p 4 == 0,p 5 == 0,cnt p 1,cnt p 2,cnt p 3)

theorem count_card (p : W) (a : D) :
    (univ.filter fun i => p i = a).card = cnt p a := by
  trans ∑ i, if p i = a then 1 else (0 : ℕ)
  · simp
  simp only [cnt, Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem code_iff (p q : W) : code p = code q ↔ tag p = tag q := by
  rw [tag_exact]
  have he : ∀ a b : D, ((a == 0) = (b == 0)) ↔ (a = 0 ↔ b = 0) := by decide
  simp only [code, Prod.mk.injEq, count_card, he]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,c1,c2,c3⟩
    constructor
    · intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    intro a ha
    fin_cases a
    · exact (ha rfl).elim
    · exact c1
    · exact c2
    · exact c3
  rintro ⟨h,k⟩
  exact ⟨h 0,h 1,h 2,h 3,h 4,h 5,k 1 (by decide),k 2 (by decide),k 3 (by decide)⟩

def options (a : D) : List D := if a = 0 then [0] else [1,2,3]
def pool (p : W) : List W :=
  (options (p 0)).flatMap fun a =>
  (options (p 1)).flatMap fun b =>
  (options (p 2)).flatMap fun c =>
  (options (p 3)).flatMap fun d =>
  (options (p 4)).flatMap fun e =>
  (options (p 5)).map fun f => ![a,b,c,d,e,f]
def fiber (p : W) := (pool p).filter fun q => code q == code p

theorem mem_fiber {p q : W} (h : tag q = tag p) : q ∈ fiber p := by
  have he := (tag_exact q p).mp h
  have ho (i) : q i ∈ options (p i) :=
    (by decide : ∀ a b : D, (a = 0 ↔ b = 0) → a ∈ options b) _ _ (he.1 i)
  simp only [fiber,pool,List.mem_filter,List.mem_flatMap,List.mem_map,beq_iff_eq]
  refine ⟨⟨q 0,ho 0,q 1,ho 1,q 2,ho 2,q 3,ho 3,q 4,ho 4,q 5,ho 5,?_⟩,(code_iff q p).mpr h⟩
  funext i
  fin_cases i <;> rfl

def choices (a : Letter) := (fiber a.2).map fun p => (a.1,p)
def scan (prev : List Letter) : List Letter → List (List Letter)
  | [] => [prev]
  | a :: l => (choices a).flatMap fun b =>
    if prev.all (fun c => phase b.2 c.2 % 2 == 0) then scan (b::prev) l else []

def positive (v : V) (a : Letter) :=
  0 < (if a.1 then -1 else 1) * grouped (R v) (tag a.2)
def fixes (v : V) (a : Letter) := mat a *ᵥ v = v

theorem scan_sound {v : V} (hv : Normal v) (hs : Stable v)
    (l prev : List Letter) (hp : ∀ a ∈ l, positive v a) (hf : ∀ a ∈ prev, fixes v a) :
    ∃ u ∈ scan prev l, ∀ a ∈ u, fixes v a := by
  induction l generalizing prev with
  | nil => exact ⟨prev,by simp [scan],hf⟩
  | cons a l ih =>
    rw [List.forall_mem_cons] at hp
    obtain ⟨p,ht,he⟩ := select_word hv hs (tag a.2) a.1 hp.1
    let b : Letter := (a.1,p)
    have hb : b ∈ choices a := List.mem_map.mpr ⟨p,mem_fiber ht,rfl⟩
    have h : prev.all (fun c => phase b.2 c.2 % 2 == 0) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      exact beq_iff_eq.mpr (fixed_comm hv he (show signed c.1 c.2 *ᵥ v = v from hf c hc))
    obtain ⟨u,hu,hu'⟩ := ih (b::prev) hp.2 (List.forall_mem_cons.mpr ⟨he,hf⟩)
    exact ⟨u,List.mem_flatMap.mpr ⟨b,hb,by rw [ite_eq_left h]; exact hu⟩,hu'⟩

end
end Uniform
