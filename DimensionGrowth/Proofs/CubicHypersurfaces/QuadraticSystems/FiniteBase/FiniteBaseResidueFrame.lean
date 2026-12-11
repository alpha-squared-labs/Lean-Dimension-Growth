/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrameTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! A rational normal frame surviving reduction certifies a polynomial
identity on the original variables. A right inverse to its rectangular
matrix reads the ten-variable cubic and its residual in the residue field. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- A certificate on the actual residue field; the common base and the
generic fibre of the output map are checked on the algebraic closure. -/
@[expose] def finiteBaseSixResidueFrame {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Prop :=
  ∃ (A : Matrix (Fin (6+4)) (Fin n) k) (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6),
    Function.Surjective A.mulVecLin ∧ F=normalFramePolynomial A H.outputs H.residual ∧
    (∀ i,M.outputs i=geometric (H.outputs i)) ∧ M.base.Finite ∧ M.genericallyFinite

/-- A rational frame and a geometric open of finite output fibres give
an effective ten-variable quotient. Its actual rational phase and the
entire geometric projective base are preserved. -/
theorem sixQuaternary_rationalQuotient {k : Type} [Field k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (A : Matrix (Fin (6+4)) (Fin n) k) (H : NormalForms k 4 6)
    (M : NormalForms (Alg k) 4 6) (sur : Function.Surjective A.mulVecLin)
    (repr : F=normalFramePolynomial A H.outputs H.residual) (defn : ∀ i,M.outputs i=geometric (H.outputs i))
    (gen : M.genericallyFinite) :
    effective F=10 ∧ ∃ (G : Poly k 10) (L : Vec k n →ₗ[k] Vec k 10), Function.Surjective L ∧
      F=linearPullback L G ∧ G.IsHomogeneous 3 ∧ ∃ N : NormalForms (Alg k) 4 6,
      N.base=M.base ∧ N.genericallyFinite ∧ (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      N.hasModel (geometric G) ∧ ∀ a x,eval ((splitEndpointCoordinates k 6 4).symm (a,x)) G=
        dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨J,right⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp sur
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let G := linearPullback J.mulVecLin F
  let N : NormalForms (Alg k) 4 6 := {M with residual:=geometric H.residual,cubic:=H.cubic.map φ}
  let E := splitEndpointCoordinates (Alg k) 6 4
  have values (x : Vec (Alg k) 4) : N.mapValue x=fun i ↦ eval x (map φ (H.outputs i)) := by
    funext i
    change eval x (M.outputs i)=eval x (geometric (H.outputs i))
    rw [defn]
  have ground (z : Vec k 10) : eval z G=dot (front (n:=4) z) (H.mapValue (back (m:=6) z))+eval (back (m:=6) z) H.residual := by
    dsimp only [G]
    rw [eval_linearPullback,repr,normalFramePolynomial_eval,mulVecLin_apply,mulVec_mulVec,right,one_mulVec]
    rfl
  have canon (z : Vec (Alg k) 10) : eval z (geometric G)=dot (front (n:=4) z) (N.mapValue (back (m:=6) z))+eval (back (m:=6) z) N.residual := by
    change eval z (map φ (linearPullback J.mulVecLin F))=_
    rw [linearPullback_baseChange,Matrix.toMatrix'_mulVecLin,eval_linearPullback,repr,normalFramePolynomial_map,
      normalFramePolynomial_eval,mulVecLin_apply,mulVec_mulVec,←Matrix.map_mul,right,
      Matrix.map_one _ φ.map_zero φ.map_one,one_mulVec]
    rw [values]
    rfl
  let P := (A.map φ).mulVecLin
  have surP : Function.Surjective P := by simpa only [Matrix.toMatrix'_mulVecLin] using geometricQuotient_surjective A.mulVecLin sur
  have geo (x : Vec (Alg k) n) : eval x (geometric F)=eval (P x) (geometric G) := by
    rw [canon,repr]
    change eval x (map φ (normalFramePolynomial A H.outputs H.residual))=_
    rw [normalFramePolynomial_map,normalFramePolynomial_eval]
    rw [values]
    rfl
  have eq : F=linearPullback A.mulVecLin G := by
    apply MvPolynomial.map_injective φ φ.injective
    rw [linearPullback_baseChange,Matrix.toMatrix'_mulVecLin]
    exact MvPolynomial.funext fun x ↦ (geo x).trans (eval_linearPullback P x (geometric G)).symm
  have model : N.hasModel (geometric G) := ⟨E.toLinearMap,E.surjective,canon⟩
  have homogeneous := homogeneous_linearPullback J.mulVecLin hom
  have rank := (effective_baseChange (E:=Alg k) F).symm.trans ((surjectiveQuotient_effective P surP geo).trans
    (N.genericallyFinite_effective model gen (homogeneous.map φ)))
  refine ⟨rank,G,A.mulVecLin,sur,eq,homogeneous,N,rfl,gen,defn,model,?_⟩
  intro a x
  have head : front (n:=4) (Fin.append a x)=a := funext (Fin.append_left a x)
  have tail : back (m:=6) (Fin.append a x)=x := funext (Fin.append_right a x)
  change eval (Fin.append a x) G=_
  simpa only [head,tail] using ground (Fin.append a x)

/-- The same matrix gives a quotient of the original cubic of effective
rank exactly ten. The displayed rational phase and the geometric model
hold for this particular quotient. -/
theorem finiteBaseSix_residueQuotient {k : Type} [Field k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (frame : finiteBaseSixResidueFrame F) :
    effective F=10 ∧ ∃ (G : Poly k 10) (L : Vec k n →ₗ[k] Vec k 10), Function.Surjective L ∧
      F=linearPullback L G ∧ G.IsHomogeneous 3 ∧ ∃ (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6),
      M.base.Finite ∧ M.genericallyFinite ∧ (∀ i,M.outputs i=geometric (H.outputs i)) ∧
      M.hasModel (geometric G) ∧ ∀ a x,eval ((splitEndpointCoordinates k 6 4).symm (a,x)) G=
        dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨A,H,M,onto,repr,outputs,base,gen⟩ := frame
  obtain ⟨rank,G,L,sur,eq,homG,N,same,generic,defn,model,values⟩ :=
    sixQuaternary_rationalQuotient hom A H M onto repr outputs gen
  exact ⟨rank,G,L,sur,eq,homG,H,N,same ▸ base,generic,defn,model,values⟩

end DimensionGrowth
