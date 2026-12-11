/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointSingularEndpoints
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.QuadraticLevelDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! At a smooth displacement the transverse parameter of the two endpoints
is a regular function of the point of the affine cone of the Gauss fibre
on a principal open. Consequently it adds no dimension. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ} {F : Poly k n}

/-- Above a nonzero covector v, these are the smooth affine representatives
of the projective Gauss fibre at [v]. -/
def cubicGaussDirection (F : Poly k n) (v : Vec k n) : Set (Vec k n) :=
  {w | eval w F = 0 ∧ ∃ a : k, a ≠ 0 ∧ gradientAt F w = a • v}

private def endpointGaussGraph (F : Poly k n) (v : Vec k n) (j : Fin n) : Chart k (1+n) :=
  let G (i : Fin n) := rename (Fin.natAdd 1) (pderiv i F)
  ⟨rename (Fin.natAdd 1) F ::
    (X ((0:Fin 1).castAdd n) * (G j - C (v j)) - C (v j)) ::
    List.ofFn (fun i ↦ C (v j) * G i - C (v i) * G j), [G j]⟩

private theorem endpointGaussGraph_mem (v : Vec k n) (j : Fin n) (t : Vec k 1) (w : Vec k n) :
    Fin.append t w ∈ (endpointGaussGraph F v j).carrier ↔ eval w F = 0 ∧
      t 0 * (gradientAt F w j - v j) = v j ∧
      (∀ i, v j * gradientAt F w i = v i * gradientAt F w j) ∧ gradientAt F w j ≠ 0 := by
  simp [endpointGaussGraph,Chart.carrier,gradientAt,eval_rename,Function.comp_def,
    -Fin.natAdd_eq_addNat,sub_eq_zero,and_assoc]

/-- For a smooth displacement, compare with its actual Gauss fibre. The graph
of the factor 1/(a−1) projects to that fibre with at most one point per w. -/
theorem unequalGradientEndpoints_le_gaussDirection [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (hom : F.IsHomogeneous 3) (h : Vec k n) (smooth : gradientAt F h ≠ 0) :
    affineDim (unequalGradientEndpoints F h) ≤ affineDim (cubicGaussDirection F (gradientAt F h)) := by
  let v := gradientAt F h
  obtain ⟨j,pivot⟩ := Function.ne_iff.mp smooth
  change v j ≠ 0 at pivot
  let U := endpointGaussGraph F v j
  let proj (i : Fin n) : Poly k (1+n) := X (i.natAdd 1)
  have reassemble (z : Vec k (1+n)) : Fin.append (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd 1) = z :=
    Fin.append_castAdd_natAdd
  have contents (z : Vec k (1+n)) (hz : z∈U.carrier) :=
    (endpointGaussGraph_mem (F:=F) v j (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd 1)).mp
      ((reassemble z).symm ▸ hz)
  have base : (fun z i ↦ eval z (proj i)) '' U.carrier ⊆ cubicGaussDirection F v := by
    rintro _ ⟨z,hz,rfl⟩
    let w := z ∘ Fin.natAdd 1
    simp only [proj,eval_X]
    change w ∈ cubicGaussDirection F v
    obtain ⟨value,_,parallel,nonzero⟩ := contents z hz
    refine ⟨value,gradientAt F w j / v j,div_ne_zero nonzero pivot,?_⟩
    funext i
    change gradientAt F w i = (gradientAt F w j / v j) * v i
    field_simp [pivot]
    linear_combination parallel i
  have fibres (w : Vec k n) : dimAtMost {z | z∈U.carrier ∧ ∀ i, eval z (proj i)=w i} (0:ℕ) := by
    apply dimAtMost_zero_of_finite
    let s := v j / (gradientAt F w j - v j)
    apply (Set.finite_singleton (Fin.append (fun _ : Fin 1 ↦ s) w)).subset
    rintro z ⟨hz,over⟩
    have tail : z ∘ Fin.natAdd 1 = w := funext fun i ↦ by simpa [proj] using over i
    let t := z ∘ Fin.castAdd n
    have put : Fin.append t w = z := by rw [←tail]; exact reassemble z
    have recov := ((endpointGaussGraph_mem v j t w).mp (put.symm ▸ hz)).2.1
    have den : gradientAt F w j-v j ≠ 0 := fun eq ↦ pivot (by simpa [eq] using recov.symm)
    have val : t 0 = s := (eq_div_iff den).mpr recov
    change z = _
    rw [←put]
    exact congrArg (fun u ↦ Fin.append u w) (funext fun i ↦ (congrArg t (Subsingleton.elim i 0)).trans val)
  obtain ⟨b,budget⟩ := U.exists_bound
  have thin := constructible_fibre_dimension U.carrier ⟨_,Chart.complexity_carrier budget⟩ proj fibres
  rw [Nat.cast_zero,add_zero] at thin
  let P (i : Fin n) : Poly k ((1+n)+0) :=
    X (((0:Fin 1).castAdd n).castAdd 0) * (X ((i.natAdd 1).castAdd 0) + C (h i))
  apply (affineDim_mono (T := parametrizedImage U.carrier P) ?_).trans
    ((parametrizedImage_dimension _ P).trans (by simpa using thin.trans (affineDim_mono base)))
  rintro x ⟨onX,onZ,a,nz,ne,pair⟩
  let w := (a-1) • x-h
  let t : Vec k 1 := fun _ ↦ (a-1)⁻¹
  obtain ⟨_,value,grad⟩ := cubicEndpoint_displacement hom onX onZ nz pair
  change gradientAt F w = a • v at grad
  refine ⟨Fin.append t w,(endpointGaussGraph_mem v j t w).mpr ⟨value,?_,?_,?_⟩,Fin.elim0,?_⟩
  · rw [grad]
    change (a-1)⁻¹*(a*v j-v j)=v j
    rw [show a*v j-v j=(a-1)*v j by ring,inv_mul_cancel_left₀ (sub_ne_zero.mpr ne)]
  · intro i
    rw [grad]
    change v j*(a*v i) = v i*(a*v j)
    ring
  · rw [grad]
    exact mul_ne_zero nz pivot
  · funext i
    simp only [P,map_mul,map_add,eval_X,eval_C,Fin.append_left,Fin.append_right]
    change (a-1)⁻¹ * ((a-1)*x i-h i+h i)=x i
    rw [sub_add_cancel,inv_mul_cancel_left₀ (sub_ne_zero.mpr ne)]

/-- The cone of the Gauss fibre has dimension at most one more than the
singular cone. After scaling by a square root, its points lie at a fixed
affine gradient level. -/
theorem cubicGaussDirection_dimension [IsAlgClosed k] [NeZero (3:k)] (hom : F.IsHomogeneous 3)
    (v : Vec k n) : affineDim (cubicGaussDirection F v) ≤ affineDim (singularCone F)+1 := by
  let S := {w | gradientAt F w=v}
  have level : affineDim S ≤ affineDim (singularCone F) := by
    apply (quadraticLevel_dimension_le_zero (fun i ↦ pderiv i F) (fun _ ↦ hom.pderiv) v).trans
    apply affineDim_mono
    intro w hw
    have vanish (i : Fin n) : eval w (pderiv i F)=0 := congrFun hw i
    have euler := congrArg (eval w) hom.sum_X_mul_pderiv
    simp only [map_sum,map_mul,vanish,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat] at euler
    exact ⟨(mul_eq_zero.mp euler.symm).resolve_left (NeZero.ne (3:k)),vanish⟩
  let P (i : Fin n) : Poly k (n+1) := X ((0 : Fin 1).natAdd n) * X (i.castAdd 1)
  apply (affineDim_mono (T:=parametrizedImage S P) ?_).trans
    ((parametrizedImage_dimension S P).trans (add_le_add_left level 1))
  rintro w ⟨_,a,nz,grad⟩
  obtain ⟨s,pow⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0<2)
  have ns : s ≠ 0 := fun e ↦ nz (by simpa [e] using pow.symm)
  refine ⟨s⁻¹ • w,?_,fun _ ↦ s,?_⟩
  · change gradientAt F (s⁻¹ • w)=v
    rw [cubicGradient_smul hom,grad,←pow,smul_smul,←mul_pow,inv_mul_cancel₀ ns,one_pow,one_smul]
  · funext i
    simp only [P,map_mul,eval_X,Fin.append_left,Fin.append_right,Pi.smul_apply,smul_eq_mul]
    rw [mul_inv_cancel_left₀ ns]

/-- For every displacement, including a singular one, the unequal-ratio
branch of the original affine endpoints is at most b+2 when the
projective singular locus has dimension b. -/
theorem unequalGradientEndpoints_dimension [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (hom : F.IsHomogeneous 3) (h : Vec k n) :
    affineDim (unequalGradientEndpoints F h) ≤ affineDim (singularCone F)+1 := by
  by_cases sing : gradientAt F h=0
  · exact unequalGradientEndpoints_singular_dimension hom h sing
  exact (unequalGradientEndpoints_le_gaussDirection hom h sing).trans (cubicGaussDirection_dimension hom _)

end DimensionGrowth
