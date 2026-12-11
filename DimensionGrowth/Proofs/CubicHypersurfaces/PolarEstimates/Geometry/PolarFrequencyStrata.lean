/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFibreComplexity
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarReductionTests
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFibreComplexity
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Bounded complexity of the singular-dimension strata for the family
of all linear sections of a fixed (2,3) intersection. Both equations
vary independently in the universal family. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

def polarFrequencySingular {k : Type} [Field k] {m : ℕ} (Q F : Poly k m) (v : Vec k m) :=
  singularCI (![Q,F,linForm v] : Fin 3 → Poly k m)

/-- Equations in the original frequency coordinates, with a fixed list
of maximal Jacobian minors before specialization to a geometric field. -/
theorem polarFrequency_equations {R : Type} [CommRing R] {m : ℕ} (Q F : Poly R m) :
    ∃ (s : ℕ) (G : Fin s → Poly (Poly R m) m), ∀ (k : Type) [Field k] (φ : R →+* k)
      (v : Vec k m), chartFibreAt φ v 1 G = polarFrequencySingular (map φ Q) (map φ F) v := by
  let l : Poly (Poly R m) m := ∑ i, C (X i) * X i
  let fs : Fin 3 → Poly (Poly R m) m := ![map C Q,map C F,l]
  obtain ⟨s,G,realize⟩ := singularSystemEquations fs
  refine ⟨s,G,?_⟩
  intro k _ φ v
  let ev := eval₂Hom φ v
  have comp : ev.comp C=φ := RingHom.ext fun _ ↦ eval₂_C ..
  have form : map ev l=linForm v := by simp [l,linForm,ev]
  have eq : (fun i ↦ map ev (fs i)) = ![map φ Q,map φ F,linForm v] := by
    funext i
    fin_cases i <;> simp [fs,map_map,comp,form]
  exact (realize k ev).trans (congrArg singularCI eq)

/-- A single complexity bound works for every subset of the possible
fibre dimensions. It depends only on m, even as the field and both
polynomials vary. -/
theorem polarFrequencyDimension_complexity (m : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (Q F : Poly k m),
      Q.totalDegree≤3 → F.totalDegree≤3 → ∀ P : WithBot ℕ∞ → Prop,
        complexity {v | P (affineDim (polarFrequencySingular Q F v))} b := by
  let a := FlagParameters m
  let U : Poly (Poly ℤ (a+a)) m := flagCubicModel (fun i ↦ X (i.castAdd a))
  let V : Poly (Poly ℤ (a+a)) m := flagCubicModel (fun i ↦ X (i.natAdd a))
  obtain ⟨s,G,realize⟩ := polarFrequency_equations U V
  obtain ⟨b,cover⟩ := fibreDimensionPredicate_complexity 1 G
  refine ⟨b,?_⟩
  intro k _ _ Q F dq df P
  let coeffs (p : Poly k m) (i : Fin a) := p.coeff ((Fintype.equivFin (flagCubicExponents m)).symm i).val
  let t := Fin.append (coeffs Q) (coeffs F)
  let φ := (aeval t : _ →ₐ[ℤ] k).toRingHom
  have recover (p : Poly k m) (d : p.totalDegree≤3) : flagCubicModel (coeffs p)=p := by
    have h := smoothCubic_originalFamily p d
    simpa only [flagCubicModel_map,Function.comp_def,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X] using h
  have quad : map φ U=Q := by
    rw [show U=_ from rfl,flagCubicModel_map]
    convert recover Q dq using 2
    funext i
    exact (aeval_X t _).trans (Fin.append_left ..)
  have cubic : map φ V=F := by
    rw [show V=_ from rfl,flagCubicModel_map]
    convert recover F df using 2
    funext i
    exact (aeval_X t _).trans (Fin.append_right ..)
  simpa only [realize,quad,cubic] using cover k φ P

theorem polarFrequency_extend {k E : Type} [Field k] [Field E] {m : ℕ} (ι : k →+* E) (v : Vec k m) :
    map ι (linForm v) = linForm (extendVec ι v) := by simp [linForm,extendVec]

/-- The origin is put in the exceptional support because its coefficient
uses the affine point count. All other directions are tested on their
actual hyperplane section. -/
def polarFrequencyJump {k : Type} [Field k] {m : ℕ} (Q F : Poly k m) (j : ℕ) : Set (Vec k m) :=
  {v | v=0 ∨ ¬dimAtMost (polarFrequencySingular Q F v) j}

theorem polarFrequencyJump_complexity (m : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (Q F : Poly k m),
      Q.totalDegree≤3 → F.totalDegree≤3 → ∀ j, complexity (polarFrequencyJump Q F j) b := by
  obtain ⟨a,allDims⟩ := polarFrequencyDimension_complexity m
  refine ⟨(m+(m+1)+1)+a,?_⟩
  intro k _ _ Q F dq df j
  let origin : Chart k m := ⟨List.ofFn X,[]⟩
  have eq : origin.carrier={(0 : Vec k m)} := by
    ext v
    simp [origin,Chart.carrier,funext_iff]
  have bounded : origin.bounded (m+1) := by simp [origin,Chart.bounded]
  have support := allDims k Q F dq df (fun d ↦ ¬ d≤(j:WithBot ℕ∞))
  have union := complexity_union_add (eq ▸ Chart.complexity_carrier bounded) support
  convert union using 1
  ext v
  change (v=0 ∨ ¬dimAtMost (polarFrequencySingular Q F v) j) ↔
    (v=0 ∨ ¬affineDim (polarFrequencySingular Q F v)≤(j : WithBot ℕ∞))
  exact or_congr_right (not_congr ⟨affineDim_le_of_dimAtMost,dimAtMost_of_affineDim_le _⟩)

end DimensionGrowth
