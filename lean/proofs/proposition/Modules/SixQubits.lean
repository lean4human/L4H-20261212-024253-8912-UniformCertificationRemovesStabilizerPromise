import PauliSystems

-- Each list entry is a sign bit and a Pauli word, with the first site on the left.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

def targetG : List Letter := [
    (false,![1,1,3,3,0,0]),
    (false,![0,3,1,3,0,1]),
    (false,![2,0,1,0,3,0]),
    (false,![3,0,3,1,0,1]),
    (false,![3,3,0,0,1,1]),
    (true,![1,0,3,0,0,2])]
def otherG : List Letter := [
    (false,![1,1,3,3,0,0]),
    (false,![0,3,3,1,0,1]),
    (false,![1,0,3,0,2,0]),
    (false,![2,1,2,0,0,1]),
    (false,![3,3,0,0,1,1]),
    (true,![2,0,1,0,0,3])]
def tests : List Letter := [
    (false,![1,1,3,3,0,0]),
    (false,![0,3,1,3,0,1]),
    (false,![2,0,1,0,3,0]),
    (false,![1,2,2,0,0,1]),
    (false,![3,0,3,1,0,1]),
    (false,![3,3,0,0,1,1]),
    (true,![1,0,3,0,0,2])]
def altTests : List Letter := [
    (false,![1,1,3,3,0,0]),
    (false,![0,3,3,1,0,1]),
    (false,![1,0,3,0,2,0]),
    (false,![2,1,2,0,0,1]),
    (false,![3,0,1,3,0,1]),
    (false,![3,3,0,0,1,1]),
    (true,![2,0,1,0,0,3])]
def eighth : W := ![3,1,2,3,3,0]

instance (a b : Letter) : Decidable (related a b) := inferInstanceAs (Decidable (phase a.2 b.2 % 2 = 0))
theorem target_comm : targetG.Pairwise related := by decide +kernel
theorem other_comm : otherG.Pairwise related := by decide +kernel

theorem two_rows : scan [] tests = [tests.reverse,altTests.reverse] := by decide +kernel

theorem branches {v : V} (hv : Normal v) (hs : Stable v)
    (ht : ∀ a ∈ tests, positive v a) :
    (∀ a ∈ targetG, fixes v a) ∨ (∀ a ∈ otherG, fixes v a) := by
  obtain ⟨u,hu,h⟩ := scan_sound hv hs tests [] ht (by simp)
  rw [two_rows] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · simp only [List.mem_reverse] at h
    left
    exact fun a ha => h a ((by decide +kernel : targetG ⊆ tests) ha)
  simp only [List.mem_reverse] at h
  right
  exact fun a ha => h a ((by decide +kernel : otherG ⊆ altTests) ha)

end
end Uniform

-- Each term denotes m times i to the power k times the Hermitian Pauli p.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

structure Term where
  m : ℕ
  k : ℕ
  p : W

def op (a : Term) := ((a.m : ℂ) * root a.k) • P a.p
def joinT (a b : Term) : Term :=
  ⟨a.m * b.m, (a.k + b.k + phase a.p b.p) % 4, combine a.p b.p⟩
def unitT (a : Letter) : Term := ⟨1, if a.1 then 2 else 0, a.2⟩
def adj (a : Term) : Term := ⟨a.m, 3 * a.k, a.p⟩

theorem op_unit (a : Letter) : op (unitT a) = mat a := by
  rcases a with ⟨b,p⟩
  cases b <;> simp [op,unitT,root,mat,signed,Complex.I_sq]

theorem op_join (a b : Term) : op (joinT a b) = op a * op b := by
  simp only [op,joinT,root_mod,smul_mul_assoc,mul_smul_comm,P_mul,smul_smul,
    Nat.cast_mul]
  simp only [root,pow_add]
  congr 1
  ring

theorem op_adj (a : Term) : op (adj a) = (op a)ᴴ := by
  simp [op,adj,conjTranspose_smul,P_star,root,pow_mul,
    show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul]]

def expand : List Letter → List Term
  | [] => [⟨1,0,0⟩]
  | a::l => expand l ++ (expand l).map (joinT (unitT a))

def value (l : List Term) := (l.map op).sum

theorem value_cons (a : Term) (l : List Term) : value (a :: l) = op a + value l := by
  simp [value]

theorem value_append (l r : List Term) : value (l ++ r) = value l + value r := by
  simp [value]

theorem value_expand (l : List Letter) : value (expand l) = total l := by
  induction l with
  | nil => simp [expand,value,total,op,P_zero,root]
  | cons a l ih =>
    rw [expand,value_append,ih,total,add_mul,one_mul,← ih]
    simp [value, Function.comp_def,op_join,op_unit,List.sum_map_mul_left]

def realWeight (a : Term) : ℤ :=
  if a.k % 4 = 0 then a.m else if a.k % 4 = 2 then -(a.m : ℤ) else 0

theorem weight_eq (a : Term) : ((a.m : ℂ) * root a.k).re = realWeight a := by
  rw [← root_mod]
  unfold realWeight
  generalize hm : a.k % 4 = k
  have hk : k < 4 := hm ▸ Nat.mod_lt _ (by decide : 0 < 4)
  interval_cases k <;> norm_num [root, pow_succ,Complex.I_mul_I]

def raw (l : List Term) (f : W → ℤ) := (l.map fun a => realWeight a * f a.p).sum

theorem coeff_value (l : List Term) (q : W) :
    coeffP (value l) q = 64 * (raw l (fun p => if p = q then 1 else 0) : ℝ) := by
  induction l with
  | nil => simp [value,coeff_trace,raw]
  | cons a l ih =>
    rw [coeff_trace,value_cons,add_mul,trace_add,Complex.add_re,← coeff_trace (value l),ih,
      op,smul_mul_assoc,trace_smul,coeff_P,smul_eq_mul]
    have wt := weight_eq a
    simp at wt
    by_cases he : a.p = q <;>
      simp [he,raw,wt]
    ring

theorem group_value (l : List Term) (t : Label 6 →₀ ℕ) :
    grouped (value l) t = 64 * (raw l (fun p => if tag p = t then 1 else 0) : ℝ) := by
  unfold grouped
  simp_rw [coeff_value]
  unfold raw
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,mul_add,ite_add_zero,
      sum_add_distrib]
    rw [← ih]
    congr 1
    rw [sum_eq_single a.p]
    · split <;> simp
    · intro b _ hb
      simp [Ne.symm hb]
    simp

def score (l : List Letter) (p : W) : ℤ :=
  raw (expand l) (fun q => if code q == code p then 1 else 0)

theorem group_scale (X : M) (r : ℝ) (t : Label 6 →₀ ℕ) :
    grouped ((r : ℂ) • X) t = r * grouped X t := by
  simp [grouped,coeff_trace,trace_smul,mul_sum,mul_ite]

theorem group_proj (l : List Letter) (p : W) : grouped (proj l) (tag p) = score l p := by
  rw [proj,← value_expand,show (64 : ℂ)⁻¹ = (((64 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
    group_scale,group_value,score]
  have he (q : W) : (if code q == code p then (1 : ℤ) else 0) =
      (if tag q = tag p then 1 else 0) := by
    by_cases h : code q = code p
    · simp [h,(code_iff q p).mp h]
    simp [h,mt (code_iff q p).mpr h]
  rw [show (fun q => if code q == code p then (1 : ℤ) else 0) = _ from funext he]
  ring

end
end Uniform

-- Seven measured sums leave two possibilities. An eighth distinguishes their projectors.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

theorem group_zero (X : M) : grouped X (tag 0) = X.trace.re := by
  unfold grouped
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp [coeff_trace,P_zero]
  intro p _ hp
  rw [ite_eq_right]
  intro he
  exact hp (funext fun i => ((tag_exact p 0).mp he).1 i |>.mpr rfl)

theorem trace_one {X : M} (hs : Xᴴ = X) (ht : grouped X (tag 0) = 1) : X.trace = 1 := by
  rw [group_zero] at ht
  have he := congrArg Matrix.trace hs
  rw [trace_conjTranspose] at he
  have hi := congrArg Complex.im he
  simp at hi
  apply Complex.ext
  · exact ht
  simp only [Complex.one_im]
  linarith

theorem tr_proj (l : List Letter) (hc : l.Pairwise related) (he : score l 0 = 1) :
    (proj l).trace = 1 := by
  apply trace_one
  · simp [proj,total_star _ hc]
  rw [group_proj,he,Int.cast_one]

theorem target_tr : (proj targetG).trace = 1 :=
  tr_proj _ target_comm (by decide +kernel)
theorem other_tr : (proj otherG).trace = 1 :=
  tr_proj _ other_comm (by decide +kernel)

theorem target_exists : ∃ v, Normal v ∧ Stable v ∧ R v = proj targetG :=
  produce targetG rfl target_comm target_tr

theorem seven : ∀ a ∈ tests, score targetG a.2 = if a.1 then -1 else 1 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem eighth_diff : score targetG eighth = -2 ∧ score otherG eighth = 2 := by
  decide +kernel

theorem unique_stable {v : V} (hv : Normal v) (hs : Stable v)
    (hd : matchSums (R v) (proj targetG)) : R v = proj targetG := by
  have ht (a : Letter) (ha : a ∈ tests) : positive v a := by
    rw [positive, hd,group_proj,seven a ha]
    split <;> norm_num
  rcases branches hv hs ht with h|h
  · exact recover rfl target_comm target_tr hv h
  have e := hd (tag eighth)
  rw [recover rfl other_comm other_tr hv h,group_proj,group_proj,eighth_diff.1,eighth_diff.2] at e
  norm_num at e

end
end Uniform

-- Conjugate by (1+4i)I + A + B - AB with A = ZZIIII and B = IIZZII.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

def Uterms : List Term :=
  [⟨1,0,0⟩, ⟨4,1,0⟩, ⟨1,0,![3,3,0,0,0,0]⟩,
   ⟨1,0,![0,0,3,3,0,0]⟩, ⟨1,2,![3,3,3,3,0,0]⟩]

def piece (u : List Term) (t : Term) :=
  (u.flatMap fun a => u.map fun b => joinT (joinT a t) (adj b)) ++
    [joinT ⟨20,2,0⟩ t]

theorem value_flat {α : Type} (l : List α) (g : α → List Term) :
    value (l.flatMap g) = (l.map fun a => value (g a)).sum := by
  induction l with
  | nil => simp [value]
  | cons a l ih => rw [List.flatMap_cons,value_append,ih,List.map_cons,List.sum_cons]

theorem value_piece (u : List Term) (t : Term) :
    value (piece u t) = value u * op t * (value u)ᴴ - (20 : ℂ) • op t := by
  have e (m : M) : (u.map fun b => m * (op b)ᴴ).sum = m * (value u)ᴴ := by
    induction u with
    | nil => simp [value]
    | cons a l ih => simp only [value_cons,List.map_cons,List.sum_cons,
        conjTranspose_add,mul_add,ih]
  rw [piece,value_append,value_flat]
  have he (a : Term) :
      value (u.map fun b => joinT (joinT a t) (adj b)) = op a * op t * (value u)ᴴ := by
    simpa only [value,List.map_map,Function.comp_def,op_join,op_adj] using e (op a * op t)
  simp_rw [he,List.sum_map_mul_right]
  simp [value,op_join,show op ⟨20,2,0⟩ = (-20 : ℂ) • (1 : M) by
    simp [op,root,P_zero,Complex.I_sq],sub_eq_add_neg]

def parts (l : List Term) := l.flatMap (piece Uterms)
def U := value Uterms
def gap := value (parts (expand targetG))
def rival := ((1280 : ℂ)⁻¹) • (U * total targetG * Uᴴ)

theorem gap_eq : gap = U * total targetG * Uᴴ - (20 : ℂ) • total targetG := by
  rw [gap,parts,value_flat,← value_expand]
  generalize expand targetG = l
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,value_piece,value_cons,mul_add,add_mul,smul_add,U]
    abel

theorem gap_rival : rival = proj targetG + ((1280 : ℂ)⁻¹) • gap := by
  rw [rival,gap_eq,proj,smul_sub,smul_smul,show (1280 : ℂ)⁻¹ * 20 = 64⁻¹ by norm_num]
  abel

theorem rival_psd : rival.PosSemidef := by
  obtain ⟨v,_,_,hv⟩ := target_exists
  have ht : (total targetG).PosSemidef := by
    have he : total targetG = (64 : ℂ) • R v := by
      rw [hv,proj,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]
    rw [he]
    exact (posSemidef_vecMulVec_self_star v).smul (by norm_num : (0 : ℂ) ≤ 64)
  exact (ht.mul_mul_conjTranspose_same U).smul (by
    rw [Complex.nonneg_iff]
    norm_num [Complex.inv_re,Complex.inv_im,Complex.normSq_apply] :
    (0 : ℂ) ≤ 1280⁻¹)

theorem raw_flat (l : List Term) (f : W → ℤ) :
    raw (parts l) f = (l.map fun a => raw (piece Uterms a) f).sum := by
  induction l with
  | nil => simp [parts,raw]
  | cons a l ih => simp [parts,raw] at ih ⊢; exact ih

def checkWord : W := ![0,3,1,3,0,1]
def sameWord (p q : W) := (p 0 == q 0) && (p 1 == q 1) && (p 2 == q 2) &&
  (p 3 == q 3) && (p 4 == q 4) && (p 5 == q 5)
theorem sameWord_iff (p q : W) : sameWord p q = true ↔ p = q := by
  simp only [sameWord,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩
    funext i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
  rintro rfl
  simp

def atomDiff (a : Term) := raw (piece Uterms a) (fun p => if sameWord p checkWord then 1 else 0)

theorem atomCheck : ((expand targetG).map atomDiff).sum = -4 := by decide +kernel

theorem rival_ne : rival ≠ proj targetG := by
  intro he
  have hz : gap = 0 := by
    have h := gap_rival
    rw [he] at h
    have he' : (1280 : ℂ)⁻¹ • gap = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    exact (smul_eq_zero.mp he').resolve_left (by norm_num)
  have ht : coeffP gap checkWord = 64 * (-4) := by
    rw [gap,coeff_value,raw_flat]
    have h := atomCheck
    unfold atomDiff at h
    simp only [sameWord_iff] at h
    rw [h]
    norm_num
  rw [hz,coeff_trace] at ht
  norm_num at ht

end
end Uniform

-- Collect real coefficients by signature. The final list certifies zero for every group.


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev Bag := List (Key × ℤ)
def put (k : Key) (x : ℤ) : Bag → Bag
  | [] => [(k,x)]
  | (j,y)::l =>
    if k == j then (k,x+y)::l else (j,y)::put k x l

def compress (l : Bag) : Bag :=
  l.foldr (fun a b => if a.2 == 0 then b else put a.1 a.2 b) []
def amount (l : Bag) (f : Key → ℤ) := (l.map fun a => a.2 * f a.1).sum

theorem put_correct (k : Key) (x : ℤ) (l : Bag) (f : Key → ℤ) :
    amount (put k x l) f = x * f k + amount l f := by
  induction l with
  | nil => simp [put,amount]
  | cons a l ih =>
    rcases a with ⟨j,y⟩
    rw [put]
    split
    next h =>
      rw [beq_iff_eq] at h
      subst j
      simp [amount,add_mul,add_assoc]
    unfold amount at *
    simp only [List.map_cons,List.sum_cons,ih,add_left_comm]

theorem compress_correct (l : Bag) (f : Key → ℤ) :
    amount (compress l) f = amount l f := by
  induction l with
  | nil => simp [compress,amount]
  | cons a l ih =>
    change amount (if a.2 == 0 then compress l else put a.1 a.2 (compress l)) f =
      a.2 * f a.1 + amount l f
    split
    next h => simp [beq_iff_eq.mp h,ih]
    rw [put_correct,ih]

def small (t : Term) : Bag :=
  compress ((piece Uterms t).map fun a => (code a.p,realWeight a))
def accumulate : List Term → Bag
  | [] => []
  | t::l => compress (small t ++ accumulate l)

theorem correct (l : List Term) (f : Key → ℤ) :
    amount (accumulate l) f = raw (parts l) (fun p => f (code p)) := by
  rw [raw_flat]
  induction l with
  | nil => simp [accumulate,amount]
  | cons a l ih =>
    have h (u v : Bag) : amount (u ++ v) f = amount u f + amount v f := by simp [amount]
    rw [accumulate,compress_correct,h,ih,small,compress_correct]
    simp [amount,raw,Function.comp_def]

theorem cancellation : (accumulate (expand targetG)).all (fun a => a.2 == 0) = true := by
  decide +kernel

theorem gap_zero (t : Label 6 →₀ ℕ) : grouped gap t = 0 := by
  classical
  let f : Key → ℤ := fun k => if ∃ q : W, code q = k ∧ tag q = t then 1 else 0
  have he (p : W) : (if tag p = t then (1 : ℤ) else 0) = f (code p) := by
    have h : (∃ q : W, code q = code p ∧ tag q = t) ↔ tag p = t := by
      constructor
      · rintro ⟨q,hq,ht⟩
        exact ((code_iff q p).mp hq).symm.trans ht
      exact fun h => ⟨p,rfl,h⟩
    simp only [f,h]
  rw [gap,group_value,funext he,← correct]
  have hz : amount (accumulate (expand targetG)) f = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [beq_iff_eq.mp (List.all_eq_true.mp cancellation a ha),zero_mul]
  rw [hz,Int.cast_zero,mul_zero]

end
end Uniform


namespace Uniform
open Matrix Finset
open scoped ComplexOrder
noncomputable section

theorem rival_data : matchSums rival (proj targetG) := by
  intro t
  rw [gap_rival]
  have he (X Y : M) : grouped (X+Y) t = grouped X t + grouped Y t := by
    simp only [grouped,coeff_trace,add_mul,trace_add,Complex.add_re,ite_add_zero,
      sum_add_distrib]
  rw [he, show (1280 : ℂ)⁻¹ = (((1280 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
    group_scale,gap_zero,mul_zero,add_zero]

theorem rival_trace : rival.trace = 1 := by
  apply trace_one rival_psd.isHermitian
  rw [rival_data _,group_zero,target_tr,Complex.one_re]

theorem counterexample : ¬finiteQuestion := by
  intro h
  obtain ⟨v,hv,hs,he⟩ := target_exists
  have hu (w : V) (hw : Normal w) (hw' : Stable w) (hd : matchSums (R w) (R v)) :
      R w = R v := by
    rw [he] at hd ⊢
    exact unique_stable hw hw' hd
  have hd : matchSums rival (R v) := by rw [he]; exact rival_data
  exact rival_ne ((show rival = R v from
    h 6 (by decide) v hv hs hu rival rival_psd rival_trace hd).trans he)

end
end Uniform
