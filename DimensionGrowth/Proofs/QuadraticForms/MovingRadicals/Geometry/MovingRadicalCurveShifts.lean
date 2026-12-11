/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalCurveFrequency
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayDisplacement
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! With the centre scalar free, the original tangent gradient belongs to
the all-directions frequency space. A nonzero normal displacement is
transverse to one of two chosen directions; the zero one costs two coordinates. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil RegularRadical
variable {k : Type} [Field k] {N e : ℕ}

private theorem twoDeterminants (p q u : Vec k 2) (apart : p 0*q 1-p 1*q 0≠0)
    (a : p 0*u 1-p 1*u 0=0) (b : q 0*u 1-q 1*u 0=0) : u=0 := by
  obtain ⟨v,w,rfl⟩ := Pencil.parameterCoordinates p q apart u
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at a b
  have h : w*(p 0*q 1-p 1*q 0)=0 := by linear_combination a
  have j : v*(p 0*q 1-p 1*q 0)=0 := by linear_combination -b
  rw [(mul_eq_zero.mp h).resolve_right apart,(mul_eq_zero.mp j).resolve_right apart]; simp

@[expose] def curveShifts (F : Poly k (N+2)) (V : Submodule k (Vec k N)) : Set (Vec k (N+2)) :=
  {h | front (n:=2) (gradientAt F h)∈V}

/-- If every permitted space on the generic chart has codimension at
least e, free scalars impose at least min(e,2) displacement conditions. -/
theorem curveShifts_dimension [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (active : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0) (keep : Vec k 2 → Prop)
    (p q : Vec k 2) (hp : keep p) (hq : keep q) (apart : p 0*q 1-p 1*q 0≠0)
    (cap : ∀ t,keep t → e+finrank k (rayFrequencySpace P t)≤N) :
    dimAtMost (curveShifts F (curveFrequencySpace P keep)) ((N+2-min e 2:ℕ):ℤ) := by
  let V := curveFrequencySpace P keep
  let d := N+2-min e 2
  let W (t) := coordinateAnnihilator (rayFrequencySpace P t)
  let S (t) := freeRayShifts F t (W t)
  have size (t) (on : keep t) : dimAtMost (S t) (d:ℤ) := by
    have sub : W t≤(P.matrix t).mulVecLin.ker := annihilator_sub_ker _ ((P.sym₀.smul _).add (P.sym₁.smul _)) _ le_sup_left
    have atT (x) (hx : x∈W t) : eval t (radicalOutput P x)=0 := by
      rw [RegularRadical.output_eval]
      change (fun i ↦ eval t (P.b i)) ⬝ᵥ x=0
      rw [dotProduct_comm]
      exact (mem_coordinateAnnihilator _ _).mp hx _ (mem_sup_right (mem_span_singleton_self _))
    have dim := freeRayShifts_dimension hom P model active t (W t) sub atT
    have sum := coordinateAnnihilator_rank (rayFrequencySpace P t)
    change finrank k (rayFrequencySpace P t)+finrank k (W t)=N at sum
    have num : 2+(N-finrank k (W t))≤d := by dsimp [d];have := cap t on;omega
    exact dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost dim).trans (by exact_mod_cast num))
  let L : Vec k (N+2) →ₗ[k] Vec k 2 := LinearMap.funLeft k k (Fin.natAdd N)
  have onto : Function.Surjective L := fun y ↦ ⟨Fin.append (0:Vec k N) y,funext (Fin.append_right _ _)⟩
  have dims := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dims
  have zero : dimAtMost (L.ker : Set (Vec k (N+2))) (d:ℤ) := dimAtMost_of_affineDim_le _ ((subspace_affineDim _).le.trans
    (by exact_mod_cast (by dsimp [d];omega : finrank k L.ker≤d)))
  apply dimAtMost_subset (T:=(S p∪S q)∪(L.ker : Set (Vec k (N+2)))) _ (dimAtMost_union (dimAtMost_union (size p hp) (size q hq)) zero)
  intro h hh
  let u := back (m:=N) (n:=2) h
  have mem (t) (on : keep t) : front (n:=2) (gradientAt F h)∈coordinateAnnihilator (W t) := by
    rw [show coordinateAnnihilator (W t)=rayFrequencySpace P t from coordinateAnnihilator_involutive _]
    exact (iInf_le (fun q : {q // keep q} ↦ rayFrequencySpace P q.val) ⟨t,on⟩) hh
  by_cases pos : p 0*u 1-p 1*u 0=0
  · by_cases second : q 0*u 1-q 1*u 0=0
    · exact Or.inr (twoDeterminants p q u apart pos second)
    · exact Or.inl (Or.inr ⟨second,mem q hq⟩)
  · exact Or.inl (Or.inl ⟨pos,mem p hp⟩)

end DimensionGrowth.MovingRadical
