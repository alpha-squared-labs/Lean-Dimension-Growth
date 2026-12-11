/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGradientImageRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGradientLevels
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.RingTheory.Nullstellensatz

/-! The extra codimension of the Hessian rank locus on the cubic, as used in the polar estimates
in singular codimension at least five and the polar pencil estimates in singular codimension four.
On each nonsingular component the gradient image loses one dimension. Its fibres are bounded by
the singular cone. All ranks refer to the original Hessian. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

omit [IsAlgClosed k] in
/-- On every closed irreducible piece of the rank-at-most r+1 locus
on the cubic, the affine gradient image has dimension at most r. -/
theorem cubicRankLocus_componentGradient {F : Poly k n} (hom : F.IsHomogeneous 3) (r : ℕ)
    (P : Ideal (Poly k n)) (prime : P.IsPrime)
    (below : vanishingIdeal k {y | eval y F=0 ∧ (hessian F y).rank≤r+1}≤P) :
    affineDim (gradientAt F '' zeroLocus k P)≤r := by
  classical
  let : P.IsPrime := prime
  let A := Poly k n ⧸ P
  let L := FractionRing A
  let φ := (IsScalarTower.toAlgHom k A L).comp (Ideal.Quotient.mkₐ k P)
  let x (i : Fin n) := φ (X i)
  have ev : aeval x=φ := by ext i; simp [x]
  have zero (f : Poly k n) : φ f=0 ↔ f∈P := by
    change algebraMap A L (Ideal.Quotient.mk P f)=0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A L),Ideal.Quotient.eq_zero_iff_mem]
  let T := zeroLocus k P
  have fp : F∈P := below (fun _ hy ↦ hy.1)
  let g (i : Fin n) := φ (pderiv i F)
  by_cases ng : g=0
  · have sub : gradientAt F '' T ⊆ {0} := by
      rintro _ ⟨y,hy,rfl⟩
      exact funext fun i ↦ hy _ ((zero _).mp (congrFun ng i))
    have dim := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite ((Set.finite_singleton _).subset sub))
    exact dim.trans (by exact_mod_cast Nat.zero_le r)
  let M : Mat (Poly k n) n := fun i j ↦ pderiv i (pderiv j F)
  let H := hessian (map (algebraMap k L) F) x
  have hmap : M.map φ.toRingHom=H := by
    ext i j
    change φ (M i j)=_
    rw [←ev]
    simp only [M,H,hessian,Matrix.of_apply,pderiv_map,eval_map,aeval_def]
  have low : H.rank≤r+1 := by
    by_contra! large
    obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor H (r+2)).mp (by omega)
    rw [←hmap,←φ.toRingHom.map_det_submatrix] at minor
    apply minor ((zero _).mpr (below ?_))
    intro y hy
    change eval y (M.submatrix a b).det=0
    rw [(eval y).map_det_submatrix]
    change ((hessian F y).submatrix a b).det=0
    by_contra nz
    have rk := (flagFrame_rank_iff_minor (hessian F y) _).mpr ⟨a,b,nz⟩
    exact (Nat.not_succ_le_self (r+1)) (rk.trans hy.2)
  let J := RingHom.ker (aeval (R := k) g).toRingHom
  let : J.IsPrime := RingHom.ker_isPrime _
  obtain ⟨d,a,dimension,ind⟩ := independent_projective_coordinates J
  let ι := Ideal.kerLiftAlg (aeval (R := k) g)
  have independent : AlgebraicIndependent k (fun i ↦ g (a i)) := by
    have lift : ∀ i, ι (Ideal.Quotient.mkₐ k J (X i)) = g i := fun i ↦ aeval_X g i
    have eq : (ι ∘ (fun i ↦ Ideal.Quotient.mkₐ k J (X (a i)))) = fun i ↦ g (a i) :=
      funext (fun i ↦ lift (a i))
    exact eq ▸ (ind.map' (f := ι) (Ideal.kerLiftAlg_injective _))
  have less := independentCubicGradients_lt_hessian hom x (ev ▸ (zero F).mpr fp)
    (by simpa only [ev] using ng) a (by simpa only [ev] using independent)
  have small : d≤r := by change d < H.rank at less; omega
  let Y := gradientAt F '' T
  have transfer : J ≤ vanishingIdeal k Y := by
    rintro f hf _ ⟨y,hy,rfl⟩
    have p : aeval (fun i ↦ pderiv i F) f ∈ P := (zero _).mp (by
      rw [comp_aeval_apply]
      exact hf)
    have atY := hy _ p
    rw [comp_aeval_apply] at atY
    exact atY
  have boundImage : affineDim Y ≤ d :=
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor transfer) (Ideal.Quotient.factor_surjective _)).trans dimension.le
  exact boundImage.trans (by exact_mod_cast small)

theorem cubicHessianOnZero_dimension {F : Poly k n} (hom : F.IsHomogeneous 3)
    {e : ℕ} (sing : affineDim (singularCone F) ≤ e) (r : ℕ) :
    affineDim {y | eval y F=0 ∧ (hessian F y).rank ≤ r+1} ≤ ↑(e+r) := by
  classical
  let S := {y | eval y F=0 ∧ (hessian F y).rank ≤ r+1}
  apply quotientDimension_of_components (vanishingIdeal k S)
  intro P hp
  let : P.IsPrime := hp.isPrime
  let T := zeroLocus k P
  let Y := gradientAt F '' T
  have eq : affineDim T = ringKrullDim (Poly k n ⧸ P) := by
    rw [show T=zeroLocus k P from rfl,affineDim,IsPrime.vanishingIdeal_zeroLocus]
  rw [←eq]
  have boundImage := cubicRankLocus_componentGradient hom r P hp.isPrime hp.le
  have fibre (v : Vec k n) : dimAtMost {y | y∈T ∧ ∀ i, eval y (pderiv i F)=v i} e :=
    dimAtMost_of_affineDim_le _ ((affineDim_mono (S := {y | y∈T ∧ ∀ i, eval y (pderiv i F)=v i})
      (T := {y | gradientAt F y=v}) (fun y hy ↦ funext hy.2)).trans ((cubicGradient_level_dimension hom v).trans sing))
  have count := constructible_fibre_dimension T (zeroLocus_complexity P) (fun i ↦ pderiv i F) fibre
  change affineDim T ≤ affineDim Y + e at count
  exact count.trans ((add_le_add_left boundImage e).trans (by exact_mod_cast (Nat.add_comm r e).le))

end DimensionGrowth
