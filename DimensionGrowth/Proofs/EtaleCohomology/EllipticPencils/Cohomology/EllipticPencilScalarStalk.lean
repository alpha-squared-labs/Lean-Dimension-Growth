/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTorsionModuleStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleModuleGerms
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticTateStalk

/-! Field embeddings on the module stalks of the elliptic pencil, before and
after scalar extension to the finite group ring of the character. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry WeierstrassCurve Polynomial
open scoped Classical WeierstrassCurve TensorProduct DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.EllipticHalving
open EllipticArtinSchreier

variable {R L M : Type} [CommRing R] [Field L] [Field M] [Algebra R L] [Algebra R M]

def torsionFieldMap (W : WeierstrassCurve R) (n : ℕ) (g : L →ₐ[R] M) :
    TwoLevel (W⁄L).toAffine.Point n →ₗ[ZMod (2^n)] TwoLevel (W⁄M).toAffine.Point n := by
  let a := Affine.Point.map (W' := W) g
  let f : TwoLevel (W⁄L).toAffine.Point n →+ TwoLevel (W⁄M).toAffine.Point n :=
    (a.comp (AddSubgroup.torsionBy _ ((2^n : ℕ) : ℤ)).subtype).codRestrict _ fun x ↦ by
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      change (2^n : ℕ) • a x.val = 0
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero]
  exact f.toZModLinearMap (2^n)

theorem fieldMap_pointCongr {V W : WeierstrassCurve R} (h : V = W) (g : L →ₐ[R] M)
    (x : (V⁄L).toAffine.Point) :
    pointCongr (congrArg (fun w : WeierstrassCurve R ↦ w.map (algebraMap R M)) h)
        (Affine.Point.map (W' := V) g x) =
      Affine.Point.map (W' := W) g
        (pointCongr (congrArg (fun w : WeierstrassCurve R ↦ w.map (algebraMap R L)) h) x) := by
  subst W
  rfl

/-- Transporting the equation over a geometric field preserves the coordinates
of the point. This also applies when the two equations have different rings of
definition and the automorphisms agree on the geometric field. -/
theorem pointCongr_over_fieldMap {D : Type} [CommRing D] [Algebra D L]
    {V : WeierstrassCurve R} {W : WeierstrassCurve D} (h : V⁄L = W⁄L)
    (g : L →ₐ[R] L) (g' : L →ₐ[D] L) (eq : ∀ z, g z = g' z) (x : (V⁄L).toAffine.Point) :
    pointCongr h (Affine.Point.map (W' := V) g x) =
      Affine.Point.map (W' := W) g' (pointCongr h x) := by
  rcases x with (_ | ⟨x,y,ns⟩)
  · change pointCongr h (Affine.Point.map (W' := V) g 0) =
      Affine.Point.map (W' := W) g' (pointCongr h 0)
    simp only [map_zero]
  · rw [Affine.Point.map_some,pointCongr_some,pointCongr_some,Affine.Point.map_some,
      Affine.Point.some.injEq]
    exact ⟨eq x,eq y⟩

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier EllipticHalving ArtinSchreierTwist.FiniteCoefficients

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k) (n : ℕ)
local notation "A" => FixedSquareEllipticOpen.Ring m d e
local notation "W" => equation m d e
local notation "B" => fullTorsionAlgebra m d e n
local notation "F" => torsionModuleSheaf m d e n
local notation "P" => torsionPointModules m d e n
local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of A))
variable (k₀ : Type) [Field k₀] [Fintype k₀]
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
  [Algebra (FixedSquareEllipticOpen.Ring m d e) Ω] [Algebra (FixedSquareEllipticOpen.Ring m d e) Ω']
local notation "Φ" => AffineEtaleStalk.modulePoint A Ω
local notation "Ψ" => AffineEtaleStalk.modulePoint A Ω'

/-- On ordinary point coordinates the comparison uses the normalized equation
and then identifies it with the original pencil equation. -/
theorem torsionModuleStalk_val (v : ↑((Φ).sheafFiber.obj F)) :
    letI := twoNeZeroAbove (halfScalar m d e) (halfScalar_spec m d e) Ω
    let x := (P).stalkLinearEquiv (Ω := Ω) (inferInstance : Algebra.Etale A B) v
    let h := congrArg (fun V : WeierstrassCurve A ↦ V.map (algebraMap A Ω)) (normalized m d e).symm
    (torsionModuleStalk m d e n Ω v).val = pointCongr h
      (fieldLayer (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e) (halfScalar_spec m d e)
        (normalizedElliptic m d e) Ω n x).val := rfl

theorem torsionModuleStalk_fieldMap (g : Ω →ₐ[A] Ω')
    (v : ↑((Φ).sheafFiber.obj F)) :
    torsionModuleStalk m d e n Ω' ((AffineEtaleStalk.modulePointMap g).sheafFiber.app F v) =
      torsionFieldMap W n g (torsionModuleStalk m d e n Ω v) := by
  let := twoNeZeroAbove (halfScalar m d e) (halfScalar_spec m d e) Ω
  let := twoNeZeroAbove (halfScalar m d e) (halfScalar_spec m d e) Ω'
  let et : Algebra.Etale A B := inferInstance
  let u := AffineEtaleStalk.modulePointMap g
  let w := u.sheafFiber.app F v
  let x := (P).stalkLinearEquiv et v
  let y := (P).stalkLinearEquiv et w
  have xy : y = g.comp x := (P).stalkLinearEquiv_fieldMap et g v
  let h := (normalized m d e).symm
  let h' := congrArg (fun V : WeierstrassCurve A ↦ V.map (algebraMap A Ω')) h
  apply Subtype.ext
  change (torsionModuleStalk m d e n Ω' w).val =
    Affine.Point.map (W' := W) g (torsionModuleStalk m d e n Ω v).val
  rw [torsionModuleStalk_val, torsionModuleStalk_val]
  exact (congrArg (fun z ↦ pointCongr h' (fieldLayer (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e) Ω' n z).val) xy).trans
    ((congrArg (pointCongr h') (fieldLayer_natural (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
      (halfScalar_spec m d e) (normalizedElliptic m d e) g n x)).trans (fieldMap_pointCongr h g _))

local notation "Λ" => Level k₀ n

/-- Scalar extension of the actual torsion module sheaf in the universal finite
coefficient ring of the given original finite field. -/
abbrev scalarTorsionSheaf := (Sheaf.composeAndSheafify J
  (ModuleCat.extendScalars.{0,0,0} (algebraMap (ZMod (2^n)) Λ))).obj F

variable (Ω)

def scalarTorsionStalk :
    ↑((Φ).sheafFiber.obj (scalarTorsionSheaf m d e n k₀)) ≃ₗ[Λ] Λ ⊗[ZMod (2^n)] TwoLevel (W⁄Ω).toAffine.Point n :=
  (EtaleLinearHom.tensorStalk (ZMod (2^n)) Λ F Φ).trans
    ((torsionModuleStalk m d e n Ω).baseChange (ZMod (2^n)) Λ _ _)

variable {Ω}

omit [Fintype k₀] in
theorem scalarTorsionStalk_fieldMap (g : Ω →ₐ[A] Ω')
    (v : ↑((Φ).sheafFiber.obj (scalarTorsionSheaf m d e n k₀))) :
    scalarTorsionStalk m d e n k₀ Ω' ((AffineEtaleStalk.modulePointMap g).sheafFiber.app
        (scalarTorsionSheaf m d e n k₀) v) =
      (torsionFieldMap W n g).baseChange Λ (scalarTorsionStalk m d e n k₀ Ω v) := by
  let u := AffineEtaleStalk.modulePointMap g
  let f := torsionModuleStalk m d e n Ω
  let f' := torsionModuleStalk m d e n Ω'
  have comp : f'.toLinearMap.comp (u.sheafFiber.app F).hom = (torsionFieldMap W n g).comp f.toLinearMap :=
    LinearMap.ext (torsionModuleStalk_fieldMap m d e n g)
  let z := EtaleLinearHom.tensorStalk (ZMod (2^n)) Λ F Φ v
  change f'.toLinearMap.baseChange Λ (EtaleLinearHom.tensorStalk (ZMod (2^n)) Λ F Ψ _) =
    (torsionFieldMap W n g).baseChange Λ (f.toLinearMap.baseChange Λ z)
  rw [EtaleLinearHom.tensorStalk_pointMap]
  have hc := congrArg (LinearMap.baseChange Λ) comp
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hc
  exact DFunLike.congr_fun hc z

variable {Q L : Type} [Field Q] [Field L] [IsSepClosed L] [Algebra Q L]
  (ι : k →+* Q) (t : Q) (f : FixedSquareEllipticOpen.Ring m d e →+* Q)
  (over : f.comp (algebraMap k[X] (FixedSquareEllipticOpen.Ring m d e)) = eval₂RingHom ι t)
local notation "V" => QuarticDoubleCover.curve (fixedSquareDoubleCover (ι m) (ι d) (ι e) t)
local notation "p" => AffineEtaleStalk.geometricPoint («A» := A) («F» := Q) (Ω := L) f

/-- The module stalk at the actual field parameter is the full torsion of its
specialized elliptic curve. -/
def fibreModuleStalk : ↑(((p).sheafFiber («A» := ModuleCat.{0} (ZMod (2^n)))).obj F) ≃ₗ[ZMod (2^n)]
    TwoLevel (V⁄L).toAffine.Point n := by
  letI := ((algebraMap Q L).comp f).toAlgebra
  let h : W⁄L = V⁄L := ((W).map_map f (algebraMap Q L)).symm.trans
    (congrArg (fun C : WeierstrassCurve Q ↦ C.map (algebraMap Q L)) (fibre m d e ι t f over))
  exact (torsionModuleStalk m d e n L).trans (onTorsionLinear (pointCongr h) n)

/-- The stalk comparison intertwines the actual Galois action on the étale
site with its action on the specialized elliptic torsion. -/
theorem fibreModuleStalk_galois (g : L ≃ₐ[Q] L) (v : ↑(((p).sheafFiber («A» := ModuleCat.{0} (ZMod (2^n)))).obj F)) :
    fibreModuleStalk m d e n ι t f over ((AffineEtaleStalk.pointMap f g).sheafFiber.app F v) =
      torsionLevelAction V n g (fibreModuleStalk m d e n ι t f over v) := by
  let := ((algebraMap Q L).comp f).toAlgebra
  let a := AffineEtaleStalk.fieldPointAutomorphism f g
  let h : W⁄L = V⁄L := ((W).map_map f (algebraMap Q L)).symm.trans
    (congrArg (fun C : WeierstrassCurve Q ↦ C.map (algebraMap Q L)) (fibre m d e ι t f over))
  let x := torsionModuleStalk m d e n L v
  let y := torsionModuleStalk m d e n L ((AffineEtaleStalk.pointMap f g).sheafFiber.app F v)
  have xy : y.val = Affine.Point.map (W' := W) a x.val :=
    congrArg Subtype.val (torsionModuleStalk_fieldMap m d e n a v)
  apply Subtype.ext
  change pointCongr h y.val = Affine.Point.map (W' := V) g.toAlgHom (pointCongr h x.val)
  exact (congrArg (pointCongr h) xy).trans (pointCongr_over_fieldMap h a g.toAlgHom (fun _ ↦ rfl) _)

end DimensionGrowth.FixedSquareEllipticOpen
