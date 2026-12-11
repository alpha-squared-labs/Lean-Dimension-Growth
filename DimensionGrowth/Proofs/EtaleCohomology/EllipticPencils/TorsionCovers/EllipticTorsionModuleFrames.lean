/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteModuleFrames
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDual
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFullTorsionAlgebra
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticTorsion
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSheetTrivialization
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.LinearAlgebra.Basis.Prod

/-! Finite étale splitting of the full torsion algebra and the comparison from a
represented module stalk to its concrete group of geometric elliptic points. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite WeierstrassCurve
open scoped TensorProduct
namespace DimensionGrowth.AffineEtaleStalk

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify

/-- A finite free étale algebra has its represented set sheaf split on a single surjective
finite étale affine cover. -/
theorem represented_splitCover (et : Algebra.Etale R B) [Module.Finite R B] [Module.Free R B] :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D) (_ : Module.Finite R D) (etD : Algebra.Etale R D),
      let U := siteObject R D etD
      Function.Surjective U.hom ∧ ∃ r : ℕ, Nonempty
        ((constantSheaf ((Spec (CommRingCat.of R)).smallEtaleTopology.over U) (Type 0)).obj (Fin r) ≅
          (sheaf R B et).over U) := by
  obtain ⟨D,_,_,_,_,etD,split⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale
    (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := B))
  obtain ⟨r,⟨e⟩⟩ := split.nonempty_algEquiv_fun
  exact ⟨D,inferInstance,inferInstance,inferInstance,etD,
    PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := D),r,⟨splitSheafIso e et etD⟩⟩

/-- A mod-sheaf represented on underlying sets by a finite free étale algebra is locally free
of rank two as soon as the geometric module stalks have rank two. -/
theorem represented_module_rankTwo {Λ : Type} [CommRing Λ] [Finite Λ] (et : Algebra.Etale R B)
    [Module.Finite R B] [Module.Free R B] (F : EtaleLinearHom.ModSheaf (Spec (.of R)) Λ)
    (iso : EtaleLinearHom.underlying F ≅ sheaf R B et)
    (stalk : ∀ x : Spec (.of R), EtaleLinearHom.HasRankTwo
      ((Scheme.pointSmallEtale (EtaleCompactSections.geometricPoint x)).sheafFiber.obj F)) :
    F.IsLocallyConstantIn _ EtaleLinearHom.HasRankTwo := by
  obtain ⟨D,_,_,_,etD,surj,r,⟨split⟩⟩ := represented_splitCover et
  let U := siteObject R D etD
  exact EtaleLinearHom.rankTwo_of_splitCover F U surj (split ≪≫
    (((Spec (.of R)).smallEtaleTopology.overPullback (Type 0) U).mapIso iso.symm)) stalk

end DimensionGrowth.AffineEtaleStalk

namespace DimensionGrowth.EllipticHalving
open EllipticQuadraticPointCount (curve)
variable {R : Type} [CommRing R] [Nontrivial R] (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic)

instance fullAlgebra_free (n : ℕ) : Module.Free R (fullAlgebra a b c i half smooth n) := by
  induction n with
  | zero => exact inferInstanceAs (Module.Free R R)
  | succ n ih =>
    let T := tower a b c i half smooth n
    let := Module.Free.of_basis T.basis.some
    exact inferInstanceAs (Module.Free R ((fullAlgebra a b c i half smooth n) × T.Carrier))

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections

variable (k : Type) [Field k] [Fintype k] {K : Type} [Field K] [Algebra k K] [NeZero (2 : K)] [NeZero (3 : K)]
    (m d e : K) (n : ℕ)
local notation "A" => FixedSquareEllipticOpen.Ring m d e
local notation "S" => Spec (CommRingCat.of A)
local notation "W" => equation m d e

/-- The entire elliptic torsion algebra including its identity component. -/
abbrev fullTorsionAlgebra := EllipticHalving.fullAlgebra (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
  (halfScalar_spec m d e) (normalizedElliptic m d e) n

/-- An identification of the geometric module stalks and of the underlying set sheaf of the
whole elliptic torsion layer suffices for vanishing of the geometric twisted H_c^0. -/
theorem representedTorsionTwistedDual_compactDegreeZero
    (F : ModSheaf S (ZMod (2^n)))
    (iso : underlying F ≅ AffineEtaleStalk.sheaf A (fullTorsionAlgebra m d e n) inferInstance)
    (stalk : ∀ x : S, HasRankTwo ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) :
    Subsingleton (compactCohomology (parameterCompactification K (fixedSquareDiscriminant m d e)).j
      (levelTwistedDual k m d e n F) 0) :=
  projectiveLine_levelTwistedDual_compactDegreeZero k m d e n F
    (AffineEtaleStalk.represented_module_rankTwo _ F iso stalk)

open EllipticQuadraticPointCount (curve)
open EllipticArtinSchreier (TwoLevel)
open scoped EllipticArtinSchreier
variable {Ω : Type} [Field Ω] [DecidableEq Ω] [IsSepClosed Ω] [NeZero (2 : Ω)]
local notation "B" => fullTorsionAlgebra m d e n
local notation "P" φ => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom φ))
local notation "E" φ => curve (φ (WeierstrassCurve.a₂ W)) (φ (WeierstrassCurve.a₄ W)) (φ (WeierstrassCurve.a₆ W))

/-- The set equivalence from an actual module stalk to the elliptic torsion subgroup, through
its represented geometric points and the explicit halving algebra. -/
def representedTorsionPointEquiv (F : ModSheaf S (ZMod (2^n)))
    (iso : underlying F ≅ AffineEtaleStalk.sheaf A B inferInstance) (φ : A →+* Ω) :
    ↑((P φ).sheafFiber.obj F : ModuleCat.{0} (ZMod (2^n))) ≃ TwoLevel (E φ).toAffine.Point n :=
  (((P φ).presheafFiberCompIso (forget (ModuleCat.{0} (ZMod (2^n))))).app F.obj).symm.toEquiv.trans
    (((P φ).sheafFiber.mapIso iso).toEquiv.trans
      ((AffineEtaleStalk.stalkOver A B inferInstance φ).trans
        (EllipticHalving.fullAlgebraPoints _ _ _ _ (halfScalar_spec m d e) (normalizedElliptic m d e) φ n)))

/-- Two-torsion power stalks get their module basis directly from the geometric elliptic
torsion basis once the represented-point identification respects addition. -/
theorem representedTorsionPoint_rankTwo (F : ModSheaf S (ZMod (2^n)))
    (iso : underlying F ≅ AffineEtaleStalk.sheaf A B inferInstance) (φ : A →+* Ω)
    (add : ∀ x y, representedTorsionPointEquiv m d e n F iso φ (x + y) =
      representedTorsionPointEquiv m d e n F iso φ x + representedTorsionPointEquiv m d e n F iso φ y) :
    HasRankTwo ((P φ).sheafFiber.obj F) := by
  let eqv := representedTorsionPointEquiv m d e n F iso φ
  let f : _ ≃+ _ := { __ := eqv, map_add' := add }
  let lin := LinearEquiv.ofBijective (f.toAddMonoidHom.toZModLinearMap (2^n)) f.bijective
  have : (E φ).IsElliptic := by rw [← EllipticHalving.map_curve]; infer_instance
  exact ⟨((EllipticArtinSchreier.geometric_compatibleBases (φ (W).a₂) (φ (W).a₄) (φ (W).a₆)).some.level n).map lin.symm⟩

/-- No separate rank assumption is needed if the geometric group law on the represented
elliptic torsion layer has been identified. -/
theorem representedTorsionTwistedDual_of_additive
    (F : ModSheaf S (ZMod (2^n))) (iso : underlying F ≅ AffineEtaleStalk.sheaf A B inferInstance)
    (add : ∀ (L : Type) [Field L] [DecidableEq L] [IsSepClosed L] [NeZero (2 : L)]
      (φ : A →+* L) (x y), representedTorsionPointEquiv m d e n F iso φ (x + y) =
        representedTorsionPointEquiv m d e n F iso φ x + representedTorsionPointEquiv m d e n F iso φ y) :
    Subsingleton (compactCohomology (parameterCompactification K (fixedSquareDiscriminant m d e)).j
      (levelTwistedDual k m d e n F) 0) := by
  apply representedTorsionTwistedDual_compactDegreeZero k m d e n F iso
  intro x
  classical
  let L := SeparableClosure (Scheme.residueField S x)
  let p := geometricPoint x
  let φ : A →+* L := (Spec.preimage p).hom
  let ι := φ.comp (algebraMap K A)
  have : NeZero (2 : L) := ⟨fun h ↦ NeZero.ne (2 : K) (ι.injective (by simpa only [map_ofNat, map_zero] using h))⟩
  have h := representedTorsionPoint_rankTwo m d e n F iso φ (add L φ)
  have hp : Spec.map (CommRingCat.ofHom φ) = p := Spec.map_preimage p
  exact Eq.mp (congrArg (fun s : Spec (.of L) ⟶ S ↦ HasRankTwo ((Scheme.pointSmallEtale s).sheafFiber.obj F)) hp) h

end DimensionGrowth.FixedSquareEllipticOpen
