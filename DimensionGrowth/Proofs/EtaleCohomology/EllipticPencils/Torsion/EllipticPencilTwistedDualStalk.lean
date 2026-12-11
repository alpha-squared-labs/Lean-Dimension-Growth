/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilScalarStalk
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFiniteTwistedDual
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomStalk

/-! Geometric stalks of the internal dual of the scalar-extended elliptic
torsion sheaf with values in the Artin–Schreier character line. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve
open scoped Classical TensorProduct WeierstrassCurve
namespace DimensionGrowth.EtaleLinearHom

variable {S : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
  (F : ModSheaf S R) (G : ModSheaf S L)
  (frames : F.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo)
  (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology)
  {M : Type} [AddCommGroup M] [Module R M] (b : ↑(Φ.sheafFiber.obj F) ≃ₗ[R] M)
  (c : ↑(Φ.sheafFiber.obj G) ≃ₗ[L] L)
set_option quotPrecheck false in
local notation "E" => Functor.obj (Sheaf.composeAndSheafify S.smallEtaleTopology
  (ModuleCat.extendScalars.{0,0,0} (algebraMap R L))) F
local notation "H" => linearHomSheaf E G

/-- A local linear map from the scalar extension of a rank-two sheaf to a
line gives a functional on the original geometric fibre over the original
coefficient ring. Both fibre identifications are explicit. -/
def stalkFunctional : ↑(Φ.sheafFiber.obj H) ≃ₗ[L] (M →ₗ[R] L) := by
  let a := (tensorStalk R L F Φ).trans (b.baseChange R L _ _)
  exact (fibreHomIso E G Φ (extendScalars_rankTwo _ F frames)).toLinearEquiv.trans
    (ModuleCat.homLinearEquiv.trans ((a.arrowCongr c).trans (LinearMap.liftBaseChangeEquiv L).symm))

theorem stalkFunctional_apply (v : fibre Φ H) (x : fibre Φ F) :
    stalkFunctional F G frames Φ b c v (b x) =
      c (fibreHomMap E G Φ v ((tensorStalk R L F Φ).symm (1 ⊗ₜ[R] x))) := by
  change c (fibreHomMap E G Φ v ((tensorStalk R L F Φ).symm
    (1 ⊗ₜ[R] b.symm (b x)))) = _
  rw [b.symm_apply_apply]

/-- Moving a functional and its argument by the same point automorphism
acts on its value through the target line. -/
theorem stalkFunctional_pointMap (u : Φ ⟶ Φ) (v : fibre Φ H)
    (x : fibre Φ F) (l : L)
    (lineAction : ∀ z : fibre Φ G, u.sheafFiber.app G z = l • z) :
    stalkFunctional F G frames Φ b c (u.sheafFiber.app H v) (b (u.sheafFiber.app F x)) =
      l * stalkFunctional F G frames Φ b c v (b x) := by
  let q := tensorStalk R L F Φ
  let y := q.symm (1 ⊗ₜ[R] x)
  have mapped : q.symm (1 ⊗ₜ[R] u.sheafFiber.app F x) = u.sheafFiber.app E y := by
    apply q.injective
    rw [q.apply_symm_apply]
    exact ((tensorStalk_pointMap R L F u y).trans
      (congrArg ((u.sheafFiber.app F).hom.baseChange L) (q.apply_symm_apply _))).symm
  have nat := ConcreteCategory.congr_hom (fibreHomMap_pointMap E G Φ u v) y
  change u.sheafFiber.app G (fibreHomMap E G Φ v y) =
    fibreHomMap E G Φ (u.sheafFiber.app H v) (u.sheafFiber.app E y) at nat
  rw [stalkFunctional_apply, stalkFunctional_apply, mapped, ← nat, lineAction, map_smul]
  rfl

end DimensionGrowth.EtaleLinearHom

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

variable {k K F Ω : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
  [Field Ω] [Algebra F Ω] [IsSepClosed Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  (m d e : K) (n : ℕ) (t : F)
local notation "𝒰" => FixedSquareEllipticOpen.Ring m d e
variable (f : FixedSquareEllipticOpen.Ring m d e →+* F)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) = eval₂RingHom (algebraMap K F) t)
local notation "r" => parameter m d e
local notation "et" => parameterCover_etale_over k m d e
local notation "Q" => levelSheaf (k := k) r et n
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f
local notation "χ" => universal k (ZMod (2^n))

include over in
omit [Fintype k] [NeZero (2:K)] [NeZero (3:K)] in
theorem evalOriginalConstants (a : k) : f (algebraMap k 𝒰 a) = algebraMap k F a := by
  have base (b : K) : f (algebraMap K 𝒰 b) = algebraMap K F b := by
    rw [IsScalarTower.algebraMap_apply K K[X] 𝒰, ← C_eq_algebraMap]
    simpa only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C] using DFunLike.congr_fun over (C b)
  rw [IsScalarTower.algebraMap_apply k K 𝒰, base, ← IsScalarTower.algebraMap_apply k K F]

include over in
/-- A root of the original additive-character cover identifies its finite
coefficient stalk with the original finite group ring, also after extending
the constant field of the pencil. -/
def finiteLineEvaluation {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t) :
    ↑(((Φ).sheafFiber (A := ModuleCat (Level k n))).obj Q) ≃ₗ[Level k n] Level k n := by
  have param := characterCover_parameter m d e t f over
  subst t
  exact characterStalkEvaluation r et χ _ (geometricBase_compatible f
    (evalOriginalConstants (k := k) m d e _ f over)) ⟨z,root⟩

include over in
theorem finiteLine_galois {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t)
    (g : Ω ≃ₐ[F] Ω) (v : EtaleLinearHom.fibre (Φ) Q) :
    (AffineEtaleStalk.pointMap f g).sheafFiber.app Q v = (character χ root g : Level k n) • v := by
  have param := characterCover_parameter m d e t f over
  subst t
  exact characterSheaf_galois_smul r et χ f (evalOriginalConstants (k := k) m d e _ f over) ⟨z,root⟩ g v

local notation "Tₙ" => torsionModuleSheaf m d e n
local notation "Dₙ" => torsionTwistedDual m d e n k
local notation "V" => QuarticDoubleCover.curve (fixedSquareDoubleCover (algebraMap K F m)
  (algebraMap K F d) (algebraMap K F e) t)

/-- At every smooth parameter, the internal twisted dual of the actual
finite sheaf is the space of functionals on the actual finite torsion
points of that same fibre. -/
def torsionTwistedDualStalk {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t) :
    ↑(((Φ).sheafFiber (A := ModuleCat (Level k n))).obj Dₙ) ≃ₗ[Level k n]
      FiniteTateFunctional k (V⁄Ω).toAffine.Point n :=
  stalkFunctional Tₙ Q (torsionModuleSheaf_rankTwo m d e n) (Φ)
    (fibreModuleStalk (L := Ω) m d e n (algebraMap K F) t f over)
    (finiteLineEvaluation m d e n t f over root)

/-- Geometric automorphisms of the actual finite sheaf act by the
inverse translation character on values and by inverse Galois
precomposition on torsion arguments. -/
theorem torsionTwistedDualStalk_galois {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t)
    (g : Ω ≃ₐ[F] Ω) (v : EtaleLinearHom.fibre (Φ) Dₙ) :
    torsionTwistedDualStalk m d e n t f over root ((AffineEtaleStalk.pointMap f g).sheafFiber.app Dₙ v) =
      finiteTwistedAction V root g n (torsionTwistedDualStalk m d e n t f over root v) := by
  let u := AffineEtaleStalk.pointMap f g
  let b := fibreModuleStalk (L := Ω) m d e n (algebraMap K F) t f over
  let c := finiteLineEvaluation m d e n t f over root
  let l : Level k n := character χ root g
  apply LinearMap.ext
  intro y
  let x := b.symm (torsionLevelAction V n g⁻¹ y)
  have hx : b x = torsionLevelAction V n g⁻¹ y := b.apply_symm_apply _
  have move : b (u.sheafFiber.app Tₙ x) = y := by
    refine (fibreModuleStalk_galois m d e n (algebraMap K F) t f over g x).trans
      ((congrArg (torsionLevelAction V n g) hx).trans ?_)
    apply Subtype.ext
    change Affine.Point.map (W' := V) g.toAlgHom (Affine.Point.map (W' := V) (g⁻¹).toAlgHom y.val) = _
    rw [Affine.Point.map_map]
    change Affine.Point.map (W' := V) (g * g⁻¹).toAlgHom y.val = _
    rw [mul_inv_cancel]
    exact Affine.Point.map_id _
  have ev := stalkFunctional_pointMap Tₙ Q (torsionModuleSheaf_rankTwo m d e n) (Φ) b c u v x l
    (finiteLine_galois m d e n t f over root g)
  rw [move, hx] at ev
  exact ev

end DimensionGrowth.FixedSquareEllipticOpen
