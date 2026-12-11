/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierStalkAction
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticCurveTrace

/-! The actual geometric-point action on the stalk of the character
sheaf gives the original additive character on geometric Frobenius. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry

namespace DimensionGrowth.ArtinSchreierTwist

variable {k A Ω Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [CommRing Λ]
  (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)

theorem characterStalkLine_value (f : A →+* Ω) (compatible : ∀ a : k, f (algebraMap k A a) = algebraMap k Ω a)
    (v : ((sitePointOf f).sheafFiber (A := ModuleCat Λ)).obj (characterSheaf r et ψ)) (y : Fibre k (f r)) :
    (characterStalkLine r et ψ f compatible v).val y =
      freeCoefficient (stalkToFree r et ψ (sitePointOf f) v) ((rootAtPoint r et f).symm y) := by
  let Φ := sitePointOf f
  let X := siteObject k r et
  exact congrArg (fun h : Φ.sheafFiber.obj (characterSheaf r et ψ) ⟶ (ModuleCat.free Λ).obj (Φ.fiber.obj X) ↦
    freeCoefficient (h v) ((rootAtPoint r et f).symm y)) (characterSheafStalk_subtype r et ψ Φ)

theorem freeCoefficient_map {X Y : Type} (j : X ⟶ Y) (inj : Function.Injective j)
    (v : (ModuleCat.free Λ).obj X) (x : X) :
    freeCoefficient ((ModuleCat.free Λ).map j v) (j x) = freeCoefficient v x :=
  Finsupp.mapDomain_apply_of_injective inj v x

variable {F : Type} [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω]
  (f : A →+* F) (over : ∀ a : k, f (algebraMap k A a) = algebraMap k F a)

local notation "φ" => RingHom.comp (algebraMap F Ω) f
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f

include over in
omit [Fintype k] [IsSepClosed Ω] in
theorem geometricBase_compatible (a : k) : φ (algebraMap k A a) = algebraMap k Ω a := by
  rw [RingHom.comp_apply, over a, IsScalarTower.algebraMap_apply k F Ω]

omit [Field k] [Algebra k A] [Algebra k Ω] [Algebra k F] [IsScalarTower k F Ω] in
theorem pointMap_root (g : Ω ≃ₐ[F] Ω) (x : geometricLifts r et φ) :
    rootAtPoint r et φ ((AffineEtaleStalk.pointMap f g).hom.app (siteObject k r et) x) =
      move (f r) g (rootAtPoint r et φ x) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (AffineEtaleStalk.geometricPointsEquiv_galois f g (Cover k r) et x) (generator k r)

/-- The small-étale point morphism defined by a Galois automorphism
acts on the computed stalk by the pullback on equivariant functions. -/
theorem characterStalkLine_galois (g : Ω ≃ₐ[F] Ω)
    (v : ((Φ).sheafFiber (A := ModuleCat Λ)).obj (characterSheaf r et ψ)) :
    characterStalkLine r et ψ φ (geometricBase_compatible f over)
      ((AffineEtaleStalk.pointMap f g).sheafFiber.app (characterSheaf r et ψ) v) =
    lineAction ψ (f r) g (characterStalkLine r et ψ φ (geometricBase_compatible f over) v) := by
  let X := siteObject k r et
  let e := rootAtPoint r et φ
  let u := AffineEtaleStalk.pointMap f g
  let j := u.hom.app X
  have inj : Function.Injective j := by
    intro x y h
    apply e.injective
    apply Subtype.ext
    apply g.injective
    exact congrArg Subtype.val (((pointMap_root r et f g x).symm.trans (congrArg e h)).trans (pointMap_root r et f g y))
  apply Subtype.ext
  funext y
  let z := move (f r) g⁻¹ y
  have moved : j (e.symm z) = e.symm y := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change e (u.hom.app X (e.symm z)) = y
    rw [pointMap_root, show rootAtPoint r et φ = e from rfl, Equiv.apply_symm_apply]
    exact Subtype.ext (g.apply_symm_apply y.val)
  have action := congrArg (fun h : (Φ).sheafFiber.obj (characterSheaf r et ψ) ⟶ (ModuleCat.free Λ).obj ((Φ).fiber.obj X) ↦ h v)
    (stalkToFree_pointMap r et ψ u)
  change (characterStalkLine r et ψ φ (geometricBase_compatible f over)
    (u.sheafFiber.app (characterSheaf r et ψ) v)).val y =
    (characterStalkLine r et ψ φ (geometricBase_compatible f over) v).val z
  rw [characterStalkLine_value, characterStalkLine_value]
  change freeCoefficient (stalkToFree r et ψ Φ (u.sheafFiber.app (characterSheaf r et ψ) v)) (e.symm y) =
    freeCoefficient (stalkToFree r et ψ Φ v) (e.symm z)
  change stalkToFree r et ψ Φ (u.sheafFiber.app (characterSheaf r et ψ) v) =
    (ModuleCat.free Λ).map j (stalkToFree r et ψ Φ v) at action
  rw [action, ← moved, freeCoefficient_map j inj]

include over in
/-- On the actual stalk, any automorphism acts by the inverse translation
character used in the local inertia and coinvariant computations. -/
theorem characterSheaf_galois_smul (x : Fibre k (φ r)) (g : Ω ≃ₐ[F] Ω)
    (v : ((Φ).sheafFiber (A := ModuleCat Λ)).obj (characterSheaf r et ψ)) :
    (AffineEtaleStalk.pointMap f g).sheafFiber.app (characterSheaf r et ψ) v =
      (character ψ x.property g : Λ) • v := by
  apply (characterStalkEvaluation r et ψ φ (geometricBase_compatible f over) x).injective
  rw [map_smul]
  simp only [characterStalkEvaluation, LinearEquiv.trans_apply]
  rw [characterStalkLine_galois r et ψ f over, lineAction_evaluate]
  rfl

/-- The actual endomorphism of the character-sheaf stalk induced by
geometric Frobenius multiplies by ψ(Tr(r)). -/
theorem characterSheaf_geometricFrobenius [Fintype F] [Algebra.IsAlgebraic F Ω]
    (v : ((Φ).sheafFiber (A := ModuleCat Λ)).obj (characterSheaf r et ψ)) (x : Fibre k (φ r)) :
    characterStalkEvaluation r et ψ φ (geometricBase_compatible f over) x
      ((AffineEtaleStalk.pointMap f (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹).sheafFiber.app
        (characterSheaf r et ψ) v) =
      ψ (Algebra.trace k F (f r)) * characterStalkEvaluation r et ψ φ (geometricBase_compatible f over) x v := by
  simp only [characterStalkEvaluation, LinearEquiv.trans_apply]
  rw [characterStalkLine_galois r et ψ f over, lineAction_frobenius]

include over in
theorem characterSheaf_frobenius_smul [Fintype F] [Algebra.IsAlgebraic F Ω]
    (v : ((Φ).sheafFiber (A := ModuleCat Λ)).obj (characterSheaf r et ψ)) :
    (AffineEtaleStalk.pointMap f (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹).sheafFiber.app
      (characterSheaf r et ψ) v = ψ (Algebra.trace k F (f r)) • v := by
  obtain ⟨z,hz⟩ := exists_root k Ω (φ r)
  let x : Fibre k (φ r) := ⟨z,hz⟩
  apply (characterStalkEvaluation r et ψ φ (geometricBase_compatible f over) x).injective
  rw [map_smul]
  exact characterSheaf_geometricFrobenius r et ψ f over v x

end DimensionGrowth.ArtinSchreierTwist

namespace DimensionGrowth.FixedSquareEllipticOpen

open ArtinSchreierTwist EllipticArtinSchreier Polynomial

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)

/-- The additive-character sheaf on the same smooth open as the elliptic
pencil, with the original complex character lifted through the chosen embedding. -/
def additiveCharacterSheaf (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Sheaf (Spec (.of (Ring m d e))).smallEtaleTopology (ModuleCat Coeff) :=
  characterSheaf (parameter m d e) (characterCover_etale m d e).1 (twoAdicLift ι ψ)

variable {F Ω : Type} [Field F] [Algebra k F] [Field Ω] [IsSepClosed Ω]
  [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]

omit [Fintype k] [NeZero (2:k)] [NeZero (3:k)] in
private theorem evaluation_on_constants (t : F) (f : Ring m d e →+* F)
    (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom (algebraMap k F) t) (a : k) :
    f (algebraMap k (Ring m d e) a) = algebraMap k F a := by
  rw [IsScalarTower.algebraMap_apply k k[X] (Ring m d e), ← Polynomial.C_eq_algebraMap]
  simpa only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C] using DFunLike.congr_fun over (C a)

/-- At closed and generic points alike, the scalar of the actual stalk
action agrees with the character computed from any root of the original
parameter, over the given field. -/
theorem additiveCharacterSheaf_galois (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (t : F) (f : Ring m d e →+* F)
    (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom (algebraMap k F) t)
    {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t) (g : Ω ≃ₐ[F] Ω)
    (v : ((AffineEtaleStalk.geometricPoint (Ω := Ω) f).sheafFiber (A := ModuleCat Coeff)).obj
      (additiveCharacterSheaf m d e ι ψ)) :
    (AffineEtaleStalk.pointMap f g).sheafFiber.app (additiveCharacterSheaf m d e ι ψ) v =
      (character (twoAdicLift ι ψ) root g : Coeff) • v := by
  have param := characterCover_parameter m d e t f over
  subst t
  exact characterSheaf_galois_smul (parameter m d e) (characterCover_etale m d e).1 (twoAdicLift ι ψ) f
    (evaluation_on_constants m d e _ f over) ⟨z,root⟩ g v

variable [Fintype F] [Algebra.IsAlgebraic F Ω]

/-- On the actual stalk of the sheaf at each finite residue-field point,
geometric Frobenius acts by a scalar of weight zero whose complex value
is the original trace character of the pencil parameter. -/
theorem additiveCharacterSheaf_frobenius (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (t : F) (f : Ring m d e →+* F)
    (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom (algebraMap k F) t) :
    let α := twoAdicLift ι ψ (Algebra.trace k F t)
    (∀ v, (AffineEtaleStalk.pointMap f (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹).sheafFiber.app
        (additiveCharacterSheaf m d e ι ψ) v = α • v) ∧ ι α = ψ (Algebra.trace k F t) ∧
      TauCeti.IsIotaPure ι (Fintype.card F) 0 α := by
  refine ⟨fun v ↦ ?_, twoAdicLift_apply ι ψ _, ?_⟩
  · exact (characterSheaf_frobenius_smul (Ω := Ω) (parameter m d e) (characterCover_etale m d e).1
        (twoAdicLift ι ψ) f (evaluation_on_constants m d e t f over) v).trans (congrArg (fun b ↦ twoAdicLift ι ψ (Algebra.trace k F b) • v)
          (characterCover_parameter m d e t f over))
  · apply TauCeti.isIotaPure_zero_of_pow_eq_one (ι := ι) (n := Fintype.card k) Fintype.card_ne_zero
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

/-- The Galois character acting on the actual geometric generic stalk of
the pencil is the one whose twists of both the Tate representation and
its dual have zero coinvariants. -/
theorem additiveCharacterSheaf_genericCoinvariants {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (large : 3 < p) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (f : Ring m d e →+* RatFunc (Alg k))
    (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom (algebraMap k (RatFunc (Alg k))) RatFunc.X) :
    ∃ χ : GeometricGroup (Alg k) →* Coeffˣ,
      (∀ g v, (AffineEtaleStalk.pointMap f g).sheafFiber.app (additiveCharacterSheaf m d e ι ψ) v = (χ g : Coeff) • v) ∧
      let ρ := extendIntegral (curveTateAction (fixedSquareGenericCurve m d e))
      Subsingleton (coefficientTwist ρ χ).Coinvariants ∧ Subsingleton (coefficientTwist ρ.dual χ).Coinvariants := by
  obtain ⟨z,hz⟩ := exists_root k (GenericPoint (Alg k)) (algebraMap (RatFunc (Alg k)) _ RatFunc.X)
  exact ⟨character (twoAdicLift ι ψ) hz, fun g v ↦ additiveCharacterSheaf_galois m d e ι ψ RatFunc.X f over hz g v,
    twoAdicLift_tateCoinvariants large (fixedSquareGenericCurve m d e) ι ψ nt hz⟩

end DimensionGrowth.FixedSquareEllipticOpen
