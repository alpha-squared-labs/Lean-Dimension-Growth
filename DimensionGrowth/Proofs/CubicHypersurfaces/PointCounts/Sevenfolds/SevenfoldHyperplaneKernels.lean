/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldHessianIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricComponentRank
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes

/-! In the hyperplane-span case each polar active on the hyperplane
has rank at least three. Along an active section vertex the cubic
cuts a kernel properly as soon as the kernel leaves the hyperplane. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] in
theorem sevenfold_hyperplanePolar_rank {F : Poly k 9} (hom : F.IsHomogeneous 3)
    {Z : Set (Vec k 9)} (prime : (vanishingIdeal k Z).IsPrime) (sing : Z⊆singularCone F)
    {H : Submodule k (Vec k 9)} (span : Submodule.span k Z=H)
    {p : Vec k 9} (ph : p∈H) (active : p∉sectionVertexSpace F H) : 3≤(hessian F p).rank := by
  have val (x : Vec k 9) : quad (hessian F p) x=2*eval x (polar F p) := by
    rw [←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom p)).2.2 x
  obtain ⟨x,xh,hit⟩ : ∃ x∈H,eval x (polar F p)≠0 := by by_contra! zero; exact active ⟨ph,zero⟩
  have three := spanningQuadric_rank Z prime _ (hessian_isSymm F p) (fun z hz ↦ by
    rw [val,eval_polar_eq_dot_gradient,show gradientAt F z=0 from funext (sing hz).2]
    simp [dot]) ⟨x,span.symm ▸ xh,(val x).trans_ne (mul_ne_zero (by norm_num) hit)⟩
  rw [span] at three
  have bound := restrictedMatrix_rank_lower (hessian F p) (hessian_isSymm F p) H
  dsimp only at bound
  omega

omit [CharZero k] in
/-- The fibre in x of the singular-kernel incidence, in the specified
open of the original cubic, has affine dimension at most five. -/
theorem sevenfold_hyperplaneKernel_fibre {F : Poly k 9}
    {H : Submodule k (Vec k 9)} {D : Poly k 9} (off : ∀ x∈H,eval x D=0)
    {a p : Vec k 9} (active : ∀ x∉H,eval x (polar F a)≠0)
    (kill : hessian F p *ᵥ a=0) (three : 3≤(hessian F p).rank) :
    dimAtMost {x | hessian F p *ᵥ x=0 ∧ eval x F=0 ∧ eval x D≠0} 5 := by
  let T := (hessian F p).mulVecLin.ker
  by_cases inc : T≤H
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx.2.2 (off x (inc hx.1)))
  obtain ⟨z,zt,zh⟩ := Set.not_subset.mp inc
  have dims := (hessian F p).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
  have cut := subspaceCut_dimension (d:=5) T F (by change finrank k (hessian F p).mulVecLin.ker≤6; omega)
    (fun _ ↦ by
      by_contra! vanish
      exact active z zh (polar_vanishes_on_subspace vanish (show a∈T from kill) z zt))
  exact dimAtMost_subset (T:={x : Vec k 9 | x∈T ∧ eval x F=0}) (fun _ h ↦ ⟨h.1,h.2.1⟩) cut

omit [CharZero k] in
/-- A pair of specified principal opens suffices for the incidence
bound. It leaves a seven-dimensional exceptional set in the eight-
dimensional cubic cone for the jump to a three-dimensional kernel fibre. -/
theorem sevenfold_hyperplaneKernel_exception {F D P : Poly k 9} (small : dimAtMost (singularCone F) 5)
    (fib : ∀ p∈singularCone F,eval p P≠0 → dimAtMost {x | hessian F p *ᵥ x=0 ∧ eval x F=0 ∧ eval x D≠0} 5) :
    ∃ Y : Set (Vec k 9),dimAtMost Y 7 ∧ ∀ x∉Y,eval x F=0 → eval x D≠0 →
      dimAtMost {p∈singularCone F | hessian F p *ᵥ x=0 ∧ eval p P≠0} 2 := by
  obtain ⟨U,eqU⟩ := singularHessianPairs_chart F
  let V : Chart k 18 := U.meet ⟨[],[rename (Fin.castAdd 9) D,rename (Fin.natAdd 9) P]⟩
  have cond (x p : Vec k 9) : Fin.append x p∈V.carrier ↔
      (eval x F=0 ∧ p∈singularCone F ∧ hessian F p *ᵥ x=0) ∧ eval x D≠0 ∧ eval p P≠0 := by
    rw [show V=_ from rfl,Chart.meet_mem,eqU,singularHessianPairs_append]
    simp [Chart.carrier,eval_rename,Function.comp_def,-Fin.natAdd_eq_addNat]
  obtain ⟨b,hb⟩ := V.exists_bound
  have complex := Chart.complexity_carrier hb
  have dim : dimAtMost V.carrier 10 := by
    apply incidence_dimension_over_tail (m:=9) (n:=9) (e:=5) V.carrier ⟨_,complex⟩ (singularCone F) small
    · intro z hz
      have eq : Fin.append (z ∘ Fin.castAdd 9) (z ∘ Fin.natAdd 9)=z := Fin.append_castAdd_natAdd
      exact ((cond ..).mp (eq.symm ▸ hz)).1.2.1
    · intro p
      by_cases hit : ∃ x,Fin.append x p∈V.carrier
      · obtain ⟨x,hx⟩ := hit
        have hp := (cond x p).mp hx
        apply dimAtMost_subset _ (fib p hp.1.2.1 hp.2.2)
        intro z hz
        have h := (cond z p).mp hz
        exact ⟨h.1.2.2,h.1.1,h.2.1⟩
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hit ⟨x,hx⟩)
  obtain ⟨_,cover⟩ := largeFibreCover 9 9 (18+b+1) 7 2
  obtain ⟨Y,_,dy,big⟩ := cover k _ complex dim
  refine ⟨Y,dy,fun x out onF openX ↦ ?_⟩
  have cap : dimAtMost {p : Vec k 9 | Fin.append x p∈V.carrier} 2 := not_not.mp (fun h ↦ out (big h))
  exact dimAtMost_subset (fun p hp ↦ (cond x p).mpr ⟨⟨onF,hp.1,hp.2.1⟩,openX,hp.2.2⟩) cap

end DimensionGrowth
