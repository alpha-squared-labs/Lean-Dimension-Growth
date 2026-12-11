/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerGeometricFrobenius
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleTensorPullback

/-! Frobenius on the tensor of the actual Artin–Schreier and quadratic
character sheaves, including at points with an extended residue field. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct
namespace DimensionGrowth.KummerSign
open EtaleLinearHom
attribute [local instance] Sheaf.monoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} {R : Type} [CommRing R]
  {Φ : S.smallEtaleTopology.Point.{0}}

/-- Scalar actions on the two stalks multiply on the sheafified tensor. -/
theorem tensorStalk_scalar (g : Φ ⟶ Φ) (F G : ModSheaf S R) (a b : R)
    (left : ∀ x, g.sheafFiber.app F x = a • x) (right : ∀ x, g.sheafFiber.app G x = b • x) :
    g.sheafFiber.app (F ⊗ G) = (a*b) • 𝟙 _ := by
  let e := Functor.Monoidal.μIso Φ.sheafFiber F G
  apply (cancel_epi e.hom).mp
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  obtain ⟨U,v,x,y,rfl,rfl⟩ := commonGermRepresentatives Φ F G x y
  let t := tensorSection F G x y
  have germ (w : Φ.fiber.obj U) : e.hom (Φ.toPresheafFiber U w F.obj x ⊗ₜ[R] Φ.toPresheafFiber U w G.obj y) =
      Φ.toPresheafFiber U w (F ⊗ G).obj t := by
    rw [← tensorGerm Φ F G w x y]
    exact Iso.inv_hom_id_apply e _
  have move (H : ModSheaf S R) (s : H.obj.obj (Opposite.op U)) :
      g.sheafFiber.app H (Φ.toPresheafFiber U v H.obj s) = Φ.toPresheafFiber U (g.hom.app U v) H.obj s :=
    ConcreteCategory.congr_hom (AffineEtaleStalk.pointMap_germ g H.obj U v) s
  change g.sheafFiber.app (F ⊗ G) (e.hom _) = (a*b) • (e.hom _)
  rw [germ v,move,← germ (g.hom.app U v),← move F x,← move G y,left,right]
  rw [TensorProduct.smul_tmul_smul]
  exact map_smul e.hom.hom _ _

variable {k A K Ω : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Algebra.IsAlgebraic K Ω]

/-- The scalar on the weighted phase at a finite-field point is the
product of the additive character of its trace and the residue-field
quadratic character of its unit. -/
theorem weightedStalk_geometricFrobenius (r u : A) (et : Algebra.Etale A (ArtinSchreierTwist.Cover k r))
    (eu : Algebra.Etale A (Cover u)) (ψ : AddChar k R) (f : A →ₐ[k] K) (hu : IsUnit u) (odd : ringChar K ≠ 2) :
    (AffineEtaleStalk.pointMap f.toRingHom (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω)⁻¹).sheafFiber.app
      (ArtinSchreierTwist.characterSheaf r et ψ ⊗ signSheaf u eu R) =
      (ψ (Algebra.trace k K (f r)) * (quadraticChar K (f u) : R)) • 𝟙 _ := by
  apply tensorStalk_scalar
  · exact ArtinSchreierTwist.characterSheaf_frobenius_smul r et ψ f.toRingHom f.commutes
  · intro x
    exact ConcreteCategory.congr_hom (signStalk_geometricFrobenius (Ω := Ω) u eu R f.toRingHom odd hu) x

end DimensionGrowth.KummerSign
