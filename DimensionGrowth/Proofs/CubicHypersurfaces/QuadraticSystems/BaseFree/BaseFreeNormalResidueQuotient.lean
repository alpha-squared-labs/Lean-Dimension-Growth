/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.Algebra.MvPolynomial.Funext

/-! The effective quotient of a geometrically base-point-free normal
presentation, taken over the actual residue field. The same geometric
quadrics present the quotient after extending scalars again. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- Any class of essential normal presentations survives passage to the
residue-field quotient with its original geometric output system. -/
theorem normalForms_residueQuotient {k : Type} [Field k] [Fintype k] {n f t : ℕ} {F : Poly k n}
    (P : NormalForms (Alg k) t f → Prop)
    (essential : ∀ (M : NormalForms (Alg k) t f) (W : Poly (Alg k) (f+t)),
      P M → M.hasModel W → W.IsHomogeneous 3 → effective W=f+t)
    (char : 3<ringChar k) (geo : geoForm 3 F) (model : geomNormal F t f P) :
    effective F=f+t ∧ ∃ (G : Poly k (f+t)) (L : Vec k n →ₗ[k] Vec k (f+t)), Function.Surjective L ∧
      F=linearPullback L G ∧ geoForm 3 G ∧ geomNormal G t f P := by
  classical
  let K := Alg k
  let φ := algebraMap k K
  obtain ⟨M,⟨P,onto,values⟩,member⟩ := model
  let E := splitEndpointCoordinates K f t
  let A := E.symm.toLinearMap.comp P
  have ontoA : Function.Surjective A := E.symm.surjective.comp onto
  obtain ⟨J,right⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ontoA)
  have sectionA (x) : A (J x)=x := DFunLike.congr_fun right x
  let W := linearPullback J (geometric F)
  have coordinates (x : Vec K (f+t)) : P (J x)=E x := E.symm.injective (by rw [E.symm_apply_apply];exact sectionA x)
  have canon (x : Vec K (f+t)) : eval x W=dot (E x).1 (M.mapValue (E x).2)+eval (E x).2 M.residual :=
    (eval_linearPullback J x (geometric F)).trans ((values (J x)).trans (by rw [coordinates]))
  have read (x) : eval x (geometric F)=eval (A x) W := by
    rw [canon,show E (A x)=P x from E.apply_symm_apply _];exact values x
  have effW := essential M W member ⟨E.toLinearMap,E.surjective,canon⟩ (homogeneous_linearPullback J (geo.1.map φ))
  have eff := (effective_baseChange (E:=K) F).symm.trans ((surjectiveQuotient_effective A ontoA read).trans effW)
  obtain ⟨G,L,R,split,represented,effG,geoG⟩ := residueCubic_effectiveQuotient char geo eff
  have surL : Function.Surjective L := fun x ↦ ⟨R x,split x⟩
  let T := (L.toMatrix'.map φ).mulVecLin
  have surT : Function.Surjective T := geometricQuotient_surjective L surL
  obtain ⟨N,inverse⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surT)
  have sectionT (x) : T (N x)=x := DFunLike.congr_fun inverse x
  let U := A.comp N
  have lifted : geometric F=linearPullback T (geometric G) := represented ▸ linearPullback_baseChange φ L G
  have quo (y) : eval y (geometric G)=eval (U y) W := by
    have base := read (N y)
    rw [lifted,eval_linearPullback,sectionT] at base
    exact base
  have equation : geometric G=linearPullback U W := MvPolynomial.funext fun x ↦ (quo x).trans (eval_linearPullback U x W).symm
  let D := Fintype.linearCombination K (fun i ↦ pderiv i (geometric G))
  have kernel : D.ker=⊥ := by
    have rank : effective (geometric G)+finrank K D.ker=f+t := (vertex_kernel_rank _).2
    have effectiveG : effective (geometric G)=f+t := (effective_baseChange (E:=K) G).trans effG
    rw [effectiveG] at rank
    exact Submodule.finrank_eq_zero.mp (by omega)
  have inj : Function.Injective U := LinearMap.ker_eq_bot.mp (bot_unique (fun x hx ↦ kernel ▸ (show x∈D.ker from by
    change polar (geometric G) x=0
    rw [equation,polar_linearPullback,show U x=0 from hx,show polar W 0=0 by simp [polar],map_zero])))
  refine ⟨eff,G,L,surL,represented,geoG,M,⟨E.toLinearMap.comp U,E.surjective.comp (LinearMap.injective_iff_surjective.mp inj),?_⟩,member⟩
  exact fun x ↦ (quo x).trans (canon (U x))

theorem baseFreeNormal_residueQuotient {k : Type} [Field k] [Fintype k] {n f t : ℕ} {F : Poly k n}
    (char : 3<ringChar k) (geo : geoForm 3 F) (model : geomNormal F t f (fun M ↦ M.base=∅)) :
    effective F=f+t ∧ ∃ (G : Poly k (f+t)) (L : Vec k n →ₗ[k] Vec k (f+t)), Function.Surjective L ∧
      F=linearPullback L G ∧ geoForm 3 G ∧ geomNormal G t f (fun M ↦ M.base=∅) := by
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd⟩
  exact normalForms_residueQuotient _ (fun M _ free form hom ↦ M.baseFree_effective form free hom) char geo model

end DimensionGrowth
