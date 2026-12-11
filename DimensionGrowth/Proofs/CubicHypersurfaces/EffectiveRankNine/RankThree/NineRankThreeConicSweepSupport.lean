/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSparse
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! Full scalar sweeps have conic tangent frequency. The discriminant
is a genuine quadratic equation on the original physical grid. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open RegularRadical
variable {k : Type} [Field k]

theorem nineRankThree_conicSweep_support {M : Mat k 6} {B : Fin 6 → Poly k 3} (V : QuadricConicFrame M B) :
    ∃ S : Set (Vec (Alg k) (9+9)),complexity S 21 ∧ codimAtLeast S 1 ∧
      ∀ z : Vec k 18,V.freeSweep (front (n:=3) (back (m:=9) z)) (back (m:=6) (front (n:=9) z)) → geomGrid S z := by
  let g : Vec k 18 →ₗ[k] Vec k 6 := LinearMap.funLeft k k (fun i : Fin 6 ↦ (i.castAdd 3).natAdd 9)
  let P (i : Fin 3) := functionalPolynomial ((dotProductEquiv k (Fin 6) (V.axes i).val).comp g)
  let Q := P 0*P 2-P 1*P 1
  have value (z : Vec k 18) : eval z Q=disc (V.frequency (g z)) := by
    simp [Q,P,eval_functionalPolynomial,QuadricConicFrame.frequency,disc,dotProductEquiv,dotProduct,pow_two]
  let w (r : Vec k 2) := quadricZeroCentreOutputs B (V.coordinates.symm (Fin.cons 0 r))
  have freq (r : Vec k 2) (i : Fin 3) : V.frequency (w r) i=veronese r i := by
    rw [QuadricConicFrame.frequency,←quadricRadicalOutput_eval,V.output,V.coordinates.apply_symm_apply,Fin.tail_cons]
  let r₀ : Vec k 2 := ![1,0]
  let r₂ : Vec k 2 := ![0,1]
  let z₀ := Fin.append (0 : Vec k 9) (Fin.append (w r₀+w r₂) (0 : Vec k 3))
  have gv : g z₀=w r₀+w r₂ := by funext i;change Fin.append _ _ _=_;rw [Fin.append_right,Fin.append_left]
  have combined (i : Fin 3) : V.frequency (g z₀) i=veronese r₀ i+veronese r₂ i := by
    rw [gv,←freq,←freq];exact dotProduct_add ..
  have nz : Q≠0 := by
    intro eq
    have at₀ := value z₀
    rw [eq,map_zero,disc,combined,combined,combined] at at₀
    simp [veronese,r₀,r₂] at at₀
  let R := geometric Q
  have nR : R≠0 := (map_ne_zero_iff _ (map_injective _ (algebraMap k (Alg k)).injective)).mpr nz
  have ph (i : Fin 3) : (P i).IsHomogeneous 1 := functionalPolynomial_hom _
  have deg : R.IsHomogeneous 2 := (((ph 0).mul (ph 2)).sub ((ph 1).mul (ph 1))).map _
  let U : Chart (Alg k) 18 := ⟨[R],[]⟩
  have carrier : U.carrier={z | eval z R=0} := by ext;simp [U,Chart.carrier]
  refine ⟨U.carrier,Chart.complexity_carrier (b:=2) (by simp [U,Chart.bounded,deg.totalDegree_le]),
    Or.inr ⟨by decide,carrier ▸ affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=17) nR)⟩,?_⟩
  intro z free
  rw [geomGrid,carrier,Set.mem_ofPred_eq,show eval (extendVec (algebraMap k (Alg k)) z) R=(algebraMap k (Alg k)) (eval z Q) from (map_eval _ _ _).symm,
    value,show disc (V.frequency (g z))=0 from free.1,map_zero]

end DimensionGrowth
