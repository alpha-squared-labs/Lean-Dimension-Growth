/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GaussDifferentials
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The two radical polars in rank three have independent differentials at
a common normal parameter. This gives rank seven in the original Hessian. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped nonZeroDivisors
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}

/-- A nonconstant ratio of polynomials over a characteristic-zero
algebraically closed field has a nonzero coordinate differential. -/
theorem polynomialPair_nonzeroDifferential {P Q : Poly k n}
    (ind : LinearIndependent k ![Q,P]) : ∃ i, P*pderiv i Q-Q*pderiv i P ≠ 0 := by
  classical
  let R := Poly k n
  let E := FractionRing R
  let : Algebra.EssFiniteType R E := Algebra.EssFiniteType.of_isLocalization E R⁰
  let : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k R E
  let ι := IsScalarTower.toAlgHom k R E
  have inj : Function.Injective ι := IsFractionRing.injective R E
  let x : Vec E n := ι ∘ X
  have spec : aeval (R:=k) x = ι := by ext i; simp [x]
  have nz : ι P ≠ 0 := (map_ne_zero_iff ι inj).mpr (linearIndependent_fin2.mp ind).1
  by_contra! all
  have eq (j) : ι P * ι (pderiv j Q) = ι Q * ι (pderiv j P) := by
    simpa only [map_sub,map_mul,map_zero,sub_eq_zero] using congrArg ι (all j)
  have ratio := functionField_derivation_constants (k:=k) (ι Q / ι P) fun d ↦ by
    have derivative (T : R) : d (ι T) = ∑ j, d (x j)*ι (pderiv j T) := by
      simpa only [spec] using derivation_aeval_coordinates d x T
    rw [d.leibniz_div,derivative,derivative]
    simp only [smul_eq_mul,Finset.mul_sum]
    have cancel : (∑ j, ι P * (d (x j)*ι (pderiv j Q))) =
        ∑ j, ι Q * (d (x j)*ι (pderiv j P)) := Finset.sum_congr rfl fun j _ ↦ by
      linear_combination d (x j) * eq j
    rw [cancel,sub_self,mul_zero]
  obtain ⟨c,hc⟩ := ratio
  exact (linearIndependent_fin2.mp ind).2 c (inj (by
    change ι (c • P) = ι Q
    rw [smul_eq_C_mul,map_mul,show ι (C c) = algebraMap k E c from ι.commutes c,hc,div_mul_cancel₀ _ nz]))

/-- The two differentials are independent on an open meeting any fixed
principal open. Euler's formula uses their common positive degree. -/
theorem quadraticPair_independentGradients {P Q : Poly k n} (p : P.IsHomogeneous 2) (q : Q.IsHomogeneous 2)
    (ind : LinearIndependent k ![Q,P]) {L : Poly k n} (nl : L ≠ 0) :
    ∃ x, eval x L ≠ 0 ∧ LinearIndependent k ![gradientAt Q x,gradientAt P x] := by
  obtain ⟨i,nonzero⟩ := polynomialPair_nonzeroDifferential ind
  let W := P*pderiv i Q-Q*pderiv i P
  have product : L*W ≠ 0 := mul_ne_zero nl nonzero
  obtain ⟨x,nx⟩ : ∃ x : Vec k n, eval x (L*W) ≠ 0 := by
    by_contra! h
    exact product (MvPolynomial.funext fun x ↦ (h x).trans (map_zero _).symm)
  rw [map_mul] at nx
  have wr : eval x P*gradientAt Q x i - eval x Q*gradientAt P x i ≠ 0 := by
    simpa only [W,map_sub,map_mul,gradientAt] using right_ne_zero_of_mul nx
  have euler (T : Poly k n) (h : T.IsHomogeneous 2) : x ⬝ᵥ gradientAt T x = 2*eval x T := by
    simpa only [dotProduct,gradientAt,map_sum,map_mul,eval_X,two_nsmul,two_mul,map_add] using
      congrArg (eval x) h.sum_X_mul_pderiv
  refine ⟨x,left_ne_zero_of_mul nx,linearIndependent_fin2.mpr ⟨?_,?_⟩⟩
  · intro vanish
    change gradientAt P x = 0 at vanish
    have value := euler P p
    rw [vanish,dotProduct_zero] at value
    exact wr (by rw [vanish,show eval x P=0 by linear_combination -value/2]; simp)
  · intro c same
    change c • gradientAt P x = gradientAt Q x at same
    have value := euler Q q
    rw [← same,dotProduct_smul,smul_eq_mul,euler P p] at value
    have compare : eval x Q = c*eval x P := by linear_combination -value/2
    apply wr
    rw [← same,compare,Pi.smul_apply,smul_eq_mul]
    ring

omit [CharZero k] [IsAlgClosed k] in
/-- Two original directions on the radical produce independent polar
polynomials. The excluded directions are exactly the full vector vertex. -/
private theorem radicalPolars_independent (F : Poly k n) (A : Submodule k (Vec k n))
    (active : n+2 ≤ effective F + finrank k A) :
    ∃ a ∈ A, ∃ b ∈ A, LinearIndependent k ![polar F a,polar F b] := by
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  let f := D.comp A.subtype
  have sub : f.ker.map A.subtype ≤ D.ker := by rintro _ ⟨x,h,rfl⟩; exact h
  have kr := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at kr
  have dim := f.finrank_range_add_finrank_ker
  change finrank k f.ker ≤ finrank k D.ker at kr
  change finrank k f.range + finrank k f.ker = finrank k A at dim
  have tot : effective F + finrank k D.ker = n := (vertex_kernel_rank F).2
  have two : 2 ≤ finrank k f.range := by omega
  let β := finBasis k f.range
  let j := Fin.castLEEmb two
  have independent := (β.linearIndependent.map' f.range.subtype f.range.ker_subtype).comp j j.injective
  obtain ⟨a,ha⟩ := (β (j 0)).property
  obtain ⟨b,hb⟩ := (β (j 1)).property
  refine ⟨a.val,a.property,b.val,b.property,?_⟩
  have eq : (f.range.subtype ∘ β) ∘ j = ![polar F a.val,polar F b.val] := by
    funext i; fin_cases i
    · exact ha.symm
    · exact hb.symm
  exact eq ▸ independent

/-- The two active radical directions have independent Hessian images
off H and on any prescribed nonempty principal open. -/
theorem normalFlag_twoActiveHessian_onOpen {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    {R : ℕ} (flag : normalFlag F A S H R) (active : n+2 ≤ effective F + finrank k A)
    {P : Poly k n} (openNonzero : P ≠ 0) :
    ∃ x ∉ H, eval x P ≠ 0 ∧ 2 ≤ finrank k (A.map (hessian F x).mulVecLin) ∧ R+4 ≤ (hessian F x).rank := by
  obtain ⟨a,ha,b,hb,ind⟩ := radicalPolars_independent F A active
  obtain ⟨y,Q,ny,_,hyper,_,_,_⟩ := flag.2.2.2
  have value (x : Vec k n) : eval x (linForm y) = dot y x := by simp [linForm,dot]
  have nl : linForm y ≠ 0 := by
    intro zero
    apply ny
    funext i
    have eq := value (Pi.single i 1)
    rw [zero,map_zero] at eq
    simpa [dot,Pi.single_apply] using eq.symm
  obtain ⟨x,nonzero,images⟩ := quadraticPair_independentGradients
    (cubicPolar_homogeneous hom b) (cubicPolar_homogeneous hom a) ind (mul_ne_zero nl openNonzero)
  rw [map_mul] at nonzero
  have outside : x ∉ H := fun hx ↦ (left_ne_zero_of_mul nonzero) ((value x).trans ((Set.ext_iff.mp hyper x).mp hx))
  have grad (v : Vec k n) : gradientAt (polar F v) x = (hessian F x) *ᵥ v := by
    have rows := (quadricHessian_spec (cubicPolar_homogeneous hom v)).2.1
    rw [cubicHessian_mul_swap hom,← cubicHessianMap_apply hom]
    ext i
    change eval x (pderiv i (polar F v)) = _
    rw [rows]
    simp [linForm,Matrix.mulVec,dotProduct]
    rfl
  have sub : Submodule.span k (Set.range ![gradientAt (polar F a) x,gradientAt (polar F b) x]) ≤
      A.map (hessian F x).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨a,ha,(grad a).symm⟩
    · exact ⟨b,hb,(grad b).symm⟩
  have rk := Submodule.finrank_mono sub
  rw [finrank_span_eq_card images,Fintype.card_fin] at rk
  exact ⟨x,outside,right_ne_zero_of_mul nonzero,rk,(Nat.add_le_add_left (Nat.mul_le_mul_left 2 rk) R).trans
    (normalFlag_offHessian_rank hom flag x outside)⟩

/-- At a single point off H the two active radical directions have a
rank-two image and the original cubic Hessian has rank at least R+4. -/
theorem normalFlag_twoActiveHessian {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    {R : ℕ} (flag : normalFlag F A S H R) (active : n+2 ≤ effective F + finrank k A) :
    ∃ x ∉ H, 2 ≤ finrank k (A.map (hessian F x).mulVecLin) ∧ R+4 ≤ (hessian F x).rank := by
  obtain ⟨x,h,_,rank,lower⟩ := normalFlag_twoActiveHessian_onOpen hom flag active (P:=1) one_ne_zero
  exact ⟨x,h,rank,lower⟩

end DimensionGrowth
