/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRegularTransform
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount

/-! In the sheared model of the moving-pencil count in eight effective variables the identity
direction equation leaves at most one U unless the original binary shift and two frequencies
vanish. The endpoint punctures are essential when the scalar shift is zero. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair

variable {k : Type} [Field k]

theorem direction_zero_iff (H : Poly k 2) (nz : H ≠ 0) (v : Vec k 3) :
    directionPolynomial 0 H v=0 ↔ v 0=0 ∧ v 1=0 := by
  have form : directionPolynomial 0 H v=H*(C (v 1)*X 0-C (v 0)*X 1) := by simp [directionPolynomial]
  rw [form,mul_eq_zero,or_iff_right nz]
  constructor
  · intro h
    have first := congrArg (eval (![0,1] : Vec k 2)) h
    have second := congrArg (eval (![1,0] : Vec k 2)) h
    exact ⟨by simpa using first,by simpa using second⟩
  · rintro ⟨a,b⟩
    simp [a,b]

variable [Fintype k]

/-- A single U costs at most 2q⁴ in the regular part, including the original
normalization. This also covers the identically zero direction cubic. -/
theorem regular_one_scalar (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (h l : Vec k 8) (U : k) (nU : U ≠ 0) :
    ‖(Fintype.card k : ℂ) * ∑ ρ ∈ quadricZeroCentreRatios k,
      ∑ y : Vec k 5, regularTerm ψ F P b H h l U ρ y‖ ≤ 2*residueSize k^4 := by
  classical
  let q := residueSize k
  have pos : 0 ≤ q := Nat.cast_nonneg _
  let v := movedFrequency b H h l U
  have slice (ρ : k) (hr : ρ ∈ quadricZeroCentreRatios k) :
      ‖∑ y : Vec k 5, regularTerm ψ F P b H h l U ρ y‖ ≤ (2*q)*q := by
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hr).2
    let σ := U/(ρ*(1-ρ))
    have ns : σ≠0 := div_ne_zero nU (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm))
    let S := {u : Vec k 3 | regularPoint P b H σ v u}
    apply (regular_sum_le_card ψ nt odd F P b H h l U ρ ns).trans
    apply mul_le_mul_of_nonneg_right _ pos
    change (S.ncard:ℝ) ≤ 2*q
    rcases S.eq_empty_or_nonempty with empty | ⟨u,hu⟩
    · simp [empty,q,residueSize]
    let L := C σ*H+C (v 2)
    have v2 : v 2 ≠ 0 := by
      have e : σ*eval (binary u) H = -v 2 := congrFun hu.2.2 2
      intro z
      exact mul_ne_zero ns hu.1 (by simpa [z] using e)
    have origin : eval (0 : Vec k 2) H=0 := by simpa using hH.eval_smul (0:k) 0
    have ne : L≠0 := by
      intro zero
      have val := congrArg (eval (0 : Vec k 2)) zero
      simp only [L,map_add,map_mul,eval_C,origin,mul_zero,zero_add,map_zero] at val
      exact v2 val
    have deg : L.totalDegree ≤ 2 := (totalDegree_add ..).trans
      (max_le ((totalDegree_mul ..).trans (by simpa using hH.totalDegree_le)) (by simp))
    have incl : binary '' S ⊆ {t | eval t L=0} := by
      rintro _ ⟨x,hx,rfl⟩
      have last : σ*eval (binary x) H= -v 2 := congrFun hx.2.2 2
      simp [L,last]
    have cap := (Set.ncard_le_ncard incl).trans (finiteFieldPolynomial_zeroCard (n:=1) L ne)
    rw [(regularPoint_injective P b H ns).ncard_image] at cap
    have ncap : S.ncard ≤ 2*Fintype.card k := cap.trans (by simpa using Nat.mul_le_mul_right (Fintype.card k) deg)
    change (S.ncard:ℝ) ≤ 2*(Fintype.card k:ℝ)
    exact_mod_cast ncap
  rw [norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum slice)) pos).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have cap : ((quadricZeroCentreRatios k).card:ℝ) ≤ q := Nat.cast_le.mpr (Finset.card_le_univ _)
  calc
    _ ≤ q*(q*((2*q)*q)) := by gcongr
    _ = 2*q^4 := by ring

def identitySum (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (H : Poly k 2)
    (h l : Vec k 8) : ℂ :=
  (Fintype.card k:ℂ) * ∑ U ∈ Finset.univ.filter (fun u : k ↦
    u≠0 ∧ directionPolynomial 0 H (movedFrequency 0 H h l u)=0),
      ∑ ρ ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5, regularTerm ψ F P 0 H h l U ρ y

omit [Fintype k] in
private theorem identity_coordinates (H : Poly k 2) (nz : H≠0) (h l : Vec k 8) (U : k) :
    directionPolynomial 0 H (movedFrequency 0 H h l U)=0 ↔
      l 0+U*(h 3*h 5)=0 ∧ l 1+U*(h 4*h 5)=0 := by
  rw [direction_zero_iff H nz]
  simp [movedFrequency,output,front,back]

omit [Fintype k] in
private theorem identity_scalar_coordinate (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2)
    (H : Poly k 2) (nz : H≠0) (h l : Vec k 8) (U ρ : k) (y : Vec k 5)
    (ns : U/(ρ*(1-ρ))≠0) (id : directionPolynomial 0 H (movedFrequency 0 H h l U)=0)
    (live : regularTerm ψ F P 0 H h l U ρ y ≠ 0) : y 2=0 ∧ h 5≠0 := by
  by_cases reg : eval (normal y) H ≠ 0 ∧ (P.matrix (normal y)).det ≠ 0
  swap
  · exact False.elim (live (by simp [regularTerm,reg]))
  by_cases ok : (onOpen P H (y-ρ • back (m:=3) h) ∧ onOpen P H (y+(1-ρ) • back (m:=3) h)) ∧
      compatible 0 H h l U ρ y
  swap
  · exact False.elim (live (by simp [regularTerm,reg,centreTerm,ok]))
  have nonzero : normal y ≠ 0 := by
    intro z
    have d := reg.2
    rw [z] at d
    simp [Pencil.matrix] at d
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nonzero
  have cmp := congrFun ok.2 i.castSucc
  obtain ⟨x0,x1⟩ := (identity_coordinates H nz h l U).mp id
  have zero : y 2=0 := by
    fin_cases i
    · change y 0≠0 at hi
      have eq : U/(ρ*(1-ρ))*(y 0*y 2)+U*(h 3*h 5)= -l 0 := by simpa [output,back,front] using cmp
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (show U/(ρ*(1-ρ))*(y 0*y 2)=0 by linear_combination eq-x0)).resolve_left ns)).resolve_left hi
    · change y 1≠0 at hi
      have eq : U/(ρ*(1-ρ))*(y 1*y 2)+U*(h 4*h 5)= -l 1 := by simpa [output,back,front] using cmp
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (show U/(ρ*(1-ρ))*(y 1*y 2)=0 by linear_combination eq-x1)).resolve_left ns)).resolve_left hi
  have openX : y 2-ρ*h 5≠0 := ok.1.1.1
  exact ⟨zero,fun w ↦ openX (by rw [zero,w,mul_zero,sub_zero])⟩

/-- Outside the four equations on p and the first two frequencies, the
entire regular identity branch in the sheared model has the small row. -/
theorem identity_fixed_bound (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (H : Poly k 2) (hH : H.IsHomogeneous 2) (nz : H≠0)
    (h l : Vec k 8) (small : ¬(h 3=0 ∧ h 4=0 ∧ l 0=0 ∧ l 1=0) ∨ h 5=0) :
    ‖identitySum ψ F P H h l‖ ≤ 2*residueSize k^4 := by
  classical
  let us := Finset.univ.filter (fun u : k ↦ u≠0 ∧ directionPolynomial 0 H (movedFrequency 0 H h l u)=0)
  let piece (u : k) := ∑ r ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5, regularTerm ψ F P 0 H h l u r y
  have unit {u} (hu : u ∈ us) := (Finset.mem_filter.mp hu).2.1
  have ident {u} (hu : u ∈ us) := (Finset.mem_filter.mp hu).2.2
  have visible {u} (hu : u ∈ us) (ne : piece u ≠ 0) : h 5≠0 := by
    obtain ⟨r,hr,vr⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨y,_,vy⟩ := Finset.exists_ne_zero_of_sum_ne_zero vr
    obtain ⟨r0,r1⟩ := (Finset.mem_filter.mp hr).2
    exact (identity_scalar_coordinate ψ F P H nz h l u r y
      (div_ne_zero (unit hu) (mul_ne_zero r0 (sub_ne_zero.mpr r1.symm))) (ident hu) vy).2
  by_cases active : ∃ u ∈ us, piece u≠0
  swap
  · push Not at active
    change ‖(Fintype.card k:ℂ)*∑ u ∈ us, piece u‖ ≤ _
    rw [Finset.sum_eq_zero active,mul_zero,norm_zero]
    positivity
  obtain ⟨u,hu,ne⟩ := active
  have w := visible hu ne
  obtain ⟨a,b⟩ := (identity_coordinates H nz h l u).mp (ident hu)
  have p : h 3≠0 ∨ h 4≠0 := by
    by_contra! z
    exact (small.resolve_right w) ⟨z.1,z.2,by simpa [z.1] using a,by simpa [z.2] using b⟩
  have unique {t} (ht : t ∈ us) : t=u := by
    obtain ⟨c,d⟩ := (identity_coordinates H nz h l t).mp (ident ht)
    rcases p with x|x
    · exact mul_right_cancel₀ (mul_ne_zero x w) (add_left_cancel (c.trans a.symm))
    · exact mul_right_cancel₀ (mul_ne_zero x w) (add_left_cancel (d.trans b.symm))
  change ‖(Fintype.card k:ℂ)*∑ t ∈ us, piece t‖ ≤ _
  rw [Finset.sum_eq_single_of_mem u hu (fun t ht ne ↦ False.elim (ne (unique ht)))]
  exact regular_one_scalar ψ nt odd F P 0 H hH h l u (unit hu)

end DimensionGrowth.MovingEightPair
