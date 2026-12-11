/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.InnerPencilDiscriminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientReducedSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.Squarefree.Basic

/-! Reducedness of the original pair excludes a repeated factor of its
linear-pencil resultant away from the leading hyperplane. A spanning
singular component excludes a repeated leading hyperplane as well. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Any repeated prime factor of the resultant of a radical pencil pair
must divide the leading coefficient of its first equation. -/
theorem innerPencilDiscriminant_repeatedFactor {L A B C₀ : Poly k n} (nz : L≠0)
    (nonzero : L*C₀-B*A≠0)
    (reduced : (Ideal.span {innerProjectionForm L A,innerProjectionForm B C₀}).IsRadical)
    {h : Poly k n} (ih : Irreducible h) (multiple : h^2∣L*C₀-B*A) : h∣L := by
  let R := Poly k n
  let T := Localization.Away L
  let α := algebraMap R T
  let v : T := -α A*IsLocalization.Away.invSelf L
  let φ := (Polynomial.eval₂RingHom α v).comp (finSuccEquiv k n).toRingHom
  have inj : Function.Injective α := IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  let _ : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  have left : v*α L= -α A := by
    dsimp only [v,α]
    rw [mul_assoc,mul_comm (IsLocalization.Away.invSelf L),IsLocalization.Away.mul_invSelf,mul_one]
  have tail (f : R) : φ (rename Fin.succ f)=α f := by
    change Polynomial.eval₂ α v (finSuccEquiv k n (rename Fin.succ f))=α f
    rw [projectionTail_rename,Polynomial.eval₂_C]
  have head : φ (X 0)=v := by
    change Polynomial.eval₂ α v (finSuccEquiv k n (X 0))=v
    rw [finSuccEquiv_X_zero,Polynomial.eval₂_X]
  let Q := innerProjectionForm L A
  let G := innerProjectionForm B C₀
  let D := L*C₀-B*A
  let J : Ideal (Poly k (n+1)) := Ideal.span {Q,G}
  have q : φ Q=0 := by
    change φ (X 0*rename Fin.succ L+rename Fin.succ A)=0
    rw [map_add,map_mul,tail,tail,head,left,neg_add_cancel]
  have g : α L*φ G=α D := by
    change α L*φ (X 0*rename Fin.succ B+rename Fin.succ C₀)=α (L*C₀-B*A)
    rw [map_add,map_mul,tail,tail,head,map_sub,map_mul,map_mul]
    linear_combination α B*left
  have dJ : rename Fin.succ D∈J := by
    apply Ideal.mem_span_pair.mpr
    refine ⟨-rename Fin.succ B,rename Fin.succ L,?_⟩
    simp only [D,Q,G,innerProjectionForm,map_sub,map_mul]
    ring
  obtain ⟨b,split⟩ := multiple
  let e := h*b
  have eq : D=h*e := (show D=h^2*b from split).trans (by ring)
  have ne : e≠0 := fun he ↦ nonzero (eq.trans (by rw [he,mul_zero]))
  have sq : (rename Fin.succ e)^2∈J := by
    have form : e^2=b*D := by rw [eq]; dsimp only [e]; ring
    rw [←map_pow,form,map_mul]
    exact J.mul_mem_left _ dJ
  obtain ⟨r,s,eq'⟩ := Ideal.mem_span_pair.mp (show rename Fin.succ e∈J from reduced ⟨2,sq⟩)
  have relation := congrArg φ eq'
  rw [map_add,map_mul,map_mul,q,mul_zero,zero_add,tail] at relation
  have divisible : α e=α D*(φ s*IsLocalization.Away.invSelf L) := by
    calc
      _ = φ s*φ G := relation.symm
      _ = (α L*φ G)*(φ s*IsLocalization.Away.invSelf L) := by
        rw [show (α L*φ G)*(φ s*IsLocalization.Away.invSelf L)=
          (α L*IsLocalization.Away.invSelf L)*(φ s*φ G) by ring]
        rw [show α L*IsLocalization.Away.invSelf L=1 from IsLocalization.Away.mul_invSelf L,one_mul]
      _ = _ := by rw [g]
  have deq : α D=α h*α e := (congrArg α eq).trans (map_mul α h e)
  rw [deq] at divisible
  have ne' : α e≠0 := fun hzero ↦ ne (inj (hzero.trans (map_zero α).symm))
  have unit : IsUnit (α h) := isUnit_iff_dvd_one.mpr ⟨φ s*IsLocalization.Away.invSelf L,
    mul_left_cancel₀ ne' (calc
      α e*1 = α e := mul_one _
      _ = _ := divisible.trans (by ring))⟩
  obtain ⟨m,div⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S:=T) L).mp unit
  exact ih.prime.dvd_of_dvd_pow div

/-- A nonzero quartic singular along a spanning integral set that meets
L≠0 cannot contain the hyperplane L twice. -/
theorem spanningSingularQuartic_not_linearSquare [CharZero k] {W : Set (Vec k n)}
    (prime : (vanishingIdeal k W).IsPrime) (spans : Submodule.span k W=⊤)
    {D L : Poly k n} (quartic : D.IsHomogeneous 4) (nd : D≠0) (cut : W⊆singularCone D)
    (linear : L.IsHomogeneous 1) (proper : L∉vanishingIdeal k W) : ¬L^2∣D := by
  rintro ⟨f,factor⟩
  let I := vanishingIdeal k W
  let T := homogeneousComponent 2 f
  have normal : D=T*L^2 := by
    have relation := congrArg (homogeneousComponent 4) (factor.trans (mul_comm ..))
    rw [homogeneousComponent_eq_self quartic,component_mul_form (linear.pow 2)] at relation
    simpa only [Nat.reduceMul,Nat.reduceSub,ite_eq_left (by decide : 2≤4)] using relation
  have nzT : T≠0 := fun zero ↦ nd (normal.trans (by rw [zero,zero_mul]))
  have lp : L^2∉I := fun h ↦ proper (prime.mem_of_pow_mem 2 h)
  have tin : T∈I := (prime.mem_or_mem (show T*L^2∈I from normal ▸ fun z hz ↦ (cut hz).1)).resolve_right lp
  have parts (i : Fin n) : pderiv i T∈I := by
    have dz : pderiv i D∈I := fun z hz ↦ (cut hz).2 i
    rw [normal,Derivation.leibniz] at dz
    have piece : (L^2)*pderiv i T∈I := by
      exact (I.add_mem_iff_right (I.mul_mem_right _ tin)).mp dz
    exact (prime.mem_or_mem piece).resolve_left lp
  obtain ⟨p,hp,z,hz,pair⟩ := nonzeroQuadric_spanningPair spans (homogeneousComponent_mem 2 f) nzT
  have grad : genericGradient z T=0 := funext fun i ↦ parts i z hz
  exact pair (by rw [grad,dotProduct_zero])

/-- Reducedness of the original pair and a spanning component of the
quartic's singular locus together imply global squarefreeness. -/
theorem innerPencilDiscriminant_squarefree [CharZero k] {W : Set (Vec k n)}
    (prime : (vanishingIdeal k W).IsPrime) (spans : Submodule.span k W=⊤)
    {L A B C₀ : Poly k n} (linear : L.IsHomogeneous 1) (proper : L∉vanishingIdeal k W)
    (quartic : (L*C₀-B*A).IsHomogeneous 4) (nonzero : L*C₀-B*A≠0) (cut : W⊆singularCone (L*C₀-B*A))
    (reduced : (Ideal.span {innerProjectionForm L A,innerProjectionForm B C₀}).IsRadical) :
    Squarefree (L*C₀-B*A) := by
  have nl : L≠0 := fun z ↦ proper (z ▸ Ideal.zero_mem _)
  have il := irreducible_of_totalDegree_eq_one (linear.totalDegree nl) (by
    intro c h; apply isUnit_iff_ne_zero.mpr; rintro rfl
    exact nl (MvPolynomial.ext L 0 fun d ↦ by simpa using h d))
  apply (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero nonzero).mpr
  intro h ih multiple
  rw [←pow_two] at multiple
  have div := innerPencilDiscriminant_repeatedFactor nl nonzero reduced ih multiple
  have assoc := ih.associated_of_dvd il div
  exact spanningSingularQuartic_not_linearSquare prime spans quartic nonzero cut linear proper
    ((pow_dvd_pow_of_dvd assoc.symm.dvd 2).trans multiple)

end DimensionGrowth
