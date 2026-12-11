/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOriginalPhase
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Five independent frequency equations over the nonzero coordinate
of an exceptional ray. Their right hand sides can vary polynomially
along the ray. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- For fixed nonzero ray coordinate a, the five equations cut out
a single affine fibre of the prescribed surjective linear map. -/
def baseLineFrequencyGraph (L : Vec k 10 →ₗ[k] Vec k 5) (P : Fin 5 → Poly k 1) :
    Set (Vec k (10+1)) := {w | let a : Vec k 1 := back w
      a 0≠0 ∧ a 0 • L (front w)=(fun i ↦ eval a (P i))}

/-- A single chart with five equations and one inequation, in bounded
degree independently of the field and all coefficients. -/
theorem baseLineFrequencyGraph_complexity (L : Vec k 10 →ₗ[k] Vec k 5) (P : Fin 5 → Poly k 1)
    (degree : ∀ i,(P i).totalDegree≤3) : complexity (baseLineFrequencyGraph L P) 18 := by
  let h : Vec k (10+1) →ₗ[k] Vec k 10 := LinearMap.funLeft k k (Fin.castAdd 1)
  let r := (0:Fin 1).natAdd 10
  let b (i : Fin 5) := functionalPolynomial ((LinearMap.proj i).comp (L.comp h))
  let eq (i : Fin 5) := X r*b i-rename (Fin.natAdd 10) (P i)
  let C : Chart k (10+1) := ⟨List.ofFn eq,[X r]⟩
  have form (w : Vec k (10+1)) (i : Fin 5) : eval w (eq i)=(back w 0)*L (front w) i-eval (back w) (P i) := by
    simp only [eq,map_sub,map_mul,eval_X,b,eval_functionalPolynomial,LinearMap.comp_apply,eval_rename]
    rfl
  have same : C.carrier=baseLineFrequencyGraph L P := by
    ext w
    simp only [C,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_ofFn_iff,List.forall_mem_cons,
      List.not_mem_nil,false_implies,implies_true,and_true,eval_X,form,sub_eq_zero,baseLineFrequencyGraph]
    exact ⟨fun h ↦ ⟨h.2,funext h.1⟩,fun h ↦ ⟨fun i ↦ congrFun h.2 i,h.1⟩⟩
  have bounded : C.bounded 6 := by
    refine ⟨by simp [C],?_⟩
    intro g mem
    simp only [C,List.mem_append,List.mem_ofFn,List.mem_singleton] at mem
    rcases mem with ⟨i,rfl⟩ | rfl
    · have dx : (X r : Poly k (10+1)).totalDegree≤1 := (totalDegree_X ..).le
      have db : (b i).totalDegree≤1 := (functionalPolynomial_hom _).totalDegree_le
      exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans ((add_le_add dx db).trans (by decide)))
        ((totalDegree_rename_le ..).trans ((degree i).trans (by decide))))
    · simp
  exact same ▸ Chart.complexity_carrier bounded

/-- Allowing the exceptional ray coordinate to move adds one dimension
to the five-dimensional fibre, over the algebraic closure in any characteristic. -/
theorem baseLineFrequencyGraph_dimension [IsAlgClosed k] (L : Vec k 10 →ₗ[k] Vec k 5)
    (onto : Function.Surjective L) (P : Fin 5 → Poly k 1) (degree : ∀ i,(P i).totalDegree≤3) :
    dimAtMost (baseLineFrequencyGraph L P) 6 := by
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have five : finrank k L.ker=5 := by omega
  apply incidence_dimension_over_tail (d:=1) (e:=5) _ ⟨_,baseLineFrequencyGraph_complexity L P degree⟩ Set.univ
    (dimAtMost_of_affineDim_le _ (affineDim_univ 1).le) (fun _ _ ↦ Set.mem_univ _)
  intro a
  let y : Vec k 5 := (a 0)⁻¹ • (fun i ↦ eval a (P i))
  apply dimAtMost_subset (d:=5) (T:={u | L u=y}) _ (by simpa only [five] using affineLinearFibre_dimension L y)
  rintro u ⟨nz,fix⟩
  have tail : (back (Fin.append u a) : Vec k 1)=a := funext fun _ ↦ Fin.append_right ..
  have head : (front (Fin.append u a) : Vec k 10)=u := funext fun _ ↦ Fin.append_left ..
  rw [tail,head] at fix
  change L u=(a 0)⁻¹ • (fun i ↦ eval a (P i))
  rw [←fix,inv_smul_smul₀ (by simpa only [tail] using nz)]

end DimensionGrowth
