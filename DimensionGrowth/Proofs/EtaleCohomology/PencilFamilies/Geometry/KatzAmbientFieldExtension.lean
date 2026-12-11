/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAmbientEulerPolynomial
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.BaseFieldInvariance
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Ample
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The ambient Euler polynomial on X gives the same values on the powers of the
pulled-back line bundle after any field extension. In particular the polynomial used
over the closed parameters is available over the generic parameter field. -/
theorem ambientTwistPolynomial_baseChange {k K : Type} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{0}} (g : Y ⟶ X) (f' : Y ⟶ Spec (.of K)) (f : X ⟶ Spec (.of k))
    (square : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) [IsProper f]
    (A : X.Modules) [IsInvertibleModule X A]
    (P : Polynomial ℚ) (ambient : ∀ n : ℤ, have := ambientPower_coherent f A n
      P.eval (n : ℚ) = (eulerCharacteristic k f (tensorPowModule X A n) : ℚ)) (n : ℤ) :
    have : IsProper f' := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) square inferInstance
    have := ambientPower_coherent f' ((Scheme.Modules.pullback g).obj A) n
    P.eval (n : ℚ) = (eulerCharacteristic K f' (tensorPowModule Y ((Scheme.Modules.pullback g).obj A) n) : ℚ) := by
  have := isProper_of_isPullback_specMapAlgebraMap k K g f' f square
  have := ambientPower_coherent f A n
  have := ambientPower_coherent f' ((Scheme.Modules.pullback g).obj A) n
  have := isCoherent_pullback_of_isPullback_specMapAlgebraMap k K g f' f square (tensorPowModule X A n)
  have hb := eulerCharacteristic_baseChange_field k K g f' f square (tensorPowModule X A n)
  let e : (Scheme.Modules.pullback g).obj (tensorPowModule X A n) ≅
      tensorPowModule Y ((Scheme.Modules.pullback g).obj A) n := Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso g A n
  have hi := eulerCharacteristic_eq_of_iso K f' e
  exact_mod_cast (ambient n).trans (congrArg (fun z : ℤ ↦ (z : ℚ)) (hb.trans hi))

/-- Transport the Euler characteristic along an isomorphism of schemes over
the same field, allowing an isomorphic presentation of the pulled-back sheaf. -/
theorem eulerCharacteristic_overIso {k : Type} [Field k] {X Y : Scheme.{0}}
    (e : X ≅ Y) (s : X ⟶ Spec (.of k)) (p : Y ⟶ Spec (.of k)) (h : e.hom ≫ p = s)
    [IsProper s] [IsProper p] (F : Y.Modules) [F.IsCoherent] (G : X.Modules) [G.IsCoherent]
    (u : (Scheme.Modules.pullback e.hom).obj F ≅ G) :
    eulerCharacteristic k s G = eulerCharacteristic k p F := by
  have sq : IsPullback e.hom s p (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ from Spec.map_id _]
    exact IsPullback.of_horiz_isIso ⟨by simpa using h⟩
  have := isCoherent_pullback_of_isPullback_specMapAlgebraMap k k e.hom s p sq F
  exact (eulerCharacteristic_eq_of_iso k s u).symm.trans
    (eulerCharacteristic_baseChange_field k k e.hom s p sq F).symm

end DimensionGrowth.Katz
