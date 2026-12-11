/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzQuadricCubicFlat
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilProjectiveFibre
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzProjectiveJacobianDimension

/-! Scheme dimensions in the quadric–cubic specialization of Katz, Theorem 13. -/

public noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth.Katz.ProjectivePencil
variable {k : Type} [Field k] {M : ℕ} (q f : Poly k (M+1)) (v : Vec k M)
    (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3)
local notation "P" => quadricCubic q f v hq hf
local notation "V" => rename (Fin.castAdd 1) (geometric (linForm v))
local notation "z₀" => X (R := Alg k) (Fin.last M)

/-- The specialized homogeneous equations, in the Jacobian row order used by KATZ. -/
theorem quadricCubic_formsAt (z : Alg k) :
    (fun j ↦ map (Polynomial.eval₂RingHom (algebraMap k (Alg k)) z) ((P).pencilEquations j)) =
      ![geometric q, geometric f, V - C z*z₀] := by
  let ev := Polynomial.eval₂RingHom (algebraMap k (Alg k)) z
  have comp : ev.comp Polynomial.C = algebraMap k (Alg k) := Polynomial.eval₂RingHom_comp_C ..
  funext i
  fin_cases i
  · change map ev (map Polynomial.C q) = geometric q
    rw [map_map,comp]; rfl
  · change map ev (map Polynomial.C f) = geometric f
    rw [map_map,comp]; rfl
  · change map ev (map Polynomial.C (rename (Fin.castAdd 1) (linForm v)) -
      C Polynomial.X * map Polynomial.C (X (Fin.last M))) = V - C z*z₀
    simp only [map_sub,map_mul,map_C,map_map,comp,map_rename,map_X]
    rw [show ev Polynomial.X = z from Polynomial.eval₂_X ..]
    rfl

/-- The algebraic-parameter equations in the dimension tests cut out the three
geometric equations in the statement. -/
theorem quadricCubic_coneAt (z : Alg k) :
    {x | ∀ j, eval₂ (Polynomial.eval₂RingHom (algebraMap k (Alg k)) z) x ((P).pencilEquations j) = 0} =
      homogeneousSection (geometric q) (geometric f) (V - C z*z₀) := by
  ext x
  simp only [Set.mem_ofPred_eq,eval₂_eq_eval_map]
  change (∀ j, eval x ((fun i ↦ map _ ((P).pencilEquations i)) j) = 0) ↔ _
  rw [quadricCubic_formsAt]
  simp [homogeneousSection,Fin.forall_fin_succ]

/-- The dimension assumption on the algebraic members controls the geometric
generic fibre of the completed trait at every parameter of the original pencil. -/
theorem quadricCubic_traitGeneric_dimension (width : 3 ≤ M)
    (fibres : ∀ z : Alg k, affineDim (homogeneousSection (geometric q) (geometric f) (V - C z*z₀)) ≤ ↑(M-2))
    (t : Alg k) : topologicalKrullDim (pullback (traitGenericParameter (Ω := Alg k)).hom
      (pullback.snd (P).projection (trait (k := k) t)) : Scheme.{0}) ≤ ↑(M-3) := by
  apply (P).pencilTraitGeneric_dimension
  intro z
  rw [quadricCubic_coneAt,show M-3+1=M-2 by omega]
  exact fibres z

/-- On the original geometric special member, the intrinsic singular locus
has dimension at most a when the three-row Jacobian defect on the cone has
dimension at most a+1. -/
theorem quadricCubic_specialSingular_dimension (z : Alg k) (a : ℕ)
    (bound : dimAtMost (singularCI ![geometric q,geometric f,V-C z*z₀]) (a+1)) :
    topologicalKrullDim (singularLocus (pullback (P).projection (pencilFieldParameter (k := k) z))) ≤ a := by
  let ev := Polynomial.eval₂RingHom (algebraMap k (Alg k)) z
  let gs := fun j ↦ map ev ((P).pencilEquations j)
  have forms : gs = ![geometric q, geometric f, V-C z*z₀] := quadricCubic_formsAt q f v hq hf z
  have pos (i : Fin 3) : (gs i).IsHomogeneous (![1,2,0] i + 1) := by
    rw [forms]
    fin_cases i
    · exact hq.map _
    · exact hf.map _
    · exact (IsHomogeneous.rename_isHomogeneous (show (geometric (linForm v)).IsHomogeneous 1 from
        ((show (linForm v).IsHomogeneous 1 from IsHomogeneous.sum _ _ 1 fun j _ ↦ isHomogeneous_C_mul_X (v j) j).map _))).sub
        ((isHomogeneous_X (Alg k) (Fin.last M)).C_mul z)
  have dim := Katz.projectiveJacobian_dimension gs (P).pencilDegrees
    (fun j ↦ ((P).pencilEquations_homogeneous j).map ev) pos a (forms.symm ▸ bound)
  exact (Katz.singularLocus_dim_le_of_iso ((P).pencilFibreIso ev).symm).trans dim

end DimensionGrowth.Katz.ProjectivePencil
