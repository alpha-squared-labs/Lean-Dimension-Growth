/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionFullSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionStalkGalois

/-! The inverse limit of the finite geometric stalks and its Galois action.
We take the limit after evaluating each finite sheaf at the point. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticArtinSchreier
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {R F Ω : Type} [CommRing R] [Nontrivial R] [Field F] [Field Ω] [Algebra F Ω]
  [DecidableEq Ω] [IsSepClosed Ω] [NeZero (2:Ω)]
  (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic) (f : R →+* F)

local notation "φ" => RingHom.comp (algebraMap F Ω) f
local notation "P" => primitiveSheaf a b c i half smooth
local notation "T" => fullSheaf a b c i half smooth
local notation "D" => fullTransition a b c i half smooth
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f

variable (W : WeierstrassCurve F)
  (model : curve (algebraMap F Ω (f a)) (algebraMap F Ω (f b)) (algebraMap F Ω (f c)) = W⁄Ω)

def onTorsion {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (n : ℕ) :
    TwoLevel A n ≃ TwoLevel B n :=
  e.toEquiv.subtypeEquiv fun x ↦ by
    change x ∈ TwoLevel A n ↔ e x ∈ TwoLevel B n
    rw [AddSubgroup.torsionBy.nsmul_iff, AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
      map_eq_zero_iff _ e.injective]

def fibreLayer (model : curve (φ a) (φ b) (φ c) = W⁄Ω) (n : ℕ) :
    (Φ).sheafFiber.obj (T n) ≃ TwoLevel (W⁄Ω).toAffine.Point n := by
  let e := pointCongr model
  exact (fullStalk a b c i half smooth φ n).trans (onTorsion e n)


theorem fibreLayer_transition (n : ℕ) (x : (Φ).sheafFiber.obj (T (n+1))) :
    (fibreLayer (Ω := Ω) a b c i half smooth f W model n) ((Φ).sheafFiber.map (D n) x) = doubleAdd _ n ((fibreLayer (Ω := Ω) a b c i half smooth f W model (n+1)) x) := by
  apply Subtype.ext
  change pointCongr model _ = (2:ℕ) • pointCongr model _
  rw [fullStalk_transition, map_nsmul]

theorem fibreLayer_galois (g : Ω ≃ₐ[F] Ω) (n : ℕ) (x : (Φ).sheafFiber.obj (T n)) :
    ((fibreLayer (Ω := Ω) a b c i half smooth f W model n) ((AffineEtaleStalk.pointMap f g).sheafFiber.app (T n) x)).val =
      Affine.Point.map (W' := W) g.toAlgHom ((fibreLayer (Ω := Ω) a b c i half smooth f W model n) x).val := by
  let u := (AffineEtaleStalk.pointMap f g).sheafFiber (A := Type)
  have natural {X Y : Sheaf (Scheme.smallEtaleTopology (Spec (.of R))) Type}
      (v : X ⟶ Y) (y : (Φ).sheafFiber.obj X) :
      u.app Y ((Φ).sheafFiber.map v y) = (Φ).sheafFiber.map v (u.app X y) :=
    u.naturality_apply v y
  induction n with
  | zero =>
    change pointCongr model 0 = Affine.Point.map (W' := W) g.toAlgHom (pointCongr model 0)
    simp only [map_zero]
  | succ n ih =>
    obtain ⟨y,rfl⟩ | ⟨y,rfl⟩ := fullStalk_cases a b c i half smooth φ n x
    · change pointCongr model (fullStalk a b c i half smooth φ (n+1) (u.app (T (n+1)) _)).val =
        Affine.Point.map (W' := W) g.toAlgHom (pointCongr model (fullStalk a b c i half smooth φ (n+1) _).val)
      erw [natural, fullStalk_inl, fullStalk_inl]
      exact ih y
    · change pointCongr model (fullStalk a b c i half smooth φ (n+1) (u.app (T (n+1)) _)).val =
        Affine.Point.map (W' := W) g.toAlgHom (pointCongr model (fullStalk a b c i half smooth φ (n+1) _).val)
      erw [natural, fullStalk_inr, fullStalk_inr]
      exact primitiveStalk_galois a b c i half smooth f W model g n y

/-- Sections of the inverse system of geometric stalks with the
transition morphisms of the original sheaves. -/
abbrev CompatibleStalks :=
  {s : ∀ n, (Φ).sheafFiber.obj (T n) // ∀ n, (Φ).sheafFiber.map (D n) (s (n+1)) = s n}

local notation "C" => CompatibleStalks (Ω := Ω) a b c i half smooth f

def tateStalk (model : curve (φ a) (φ b) (φ c) = W⁄Ω) :
    C ≃ twoAdicTate (W⁄Ω).toAffine.Point where
  toFun s := ⟨fun n ↦ (fibreLayer (Ω := Ω) a b c i half smooth f W model n) (s.val n), fun n ↦
    (fibreLayer_transition a b c i half smooth f W model n (s.val (n+1))).symm.trans
      (congrArg ((fibreLayer (Ω := Ω) a b c i half smooth f W model n)) (s.property n))⟩
  invFun x := ⟨fun n ↦ (fibreLayer (Ω := Ω) a b c i half smooth f W model n).symm (x.val n), fun n ↦ by
    apply (fibreLayer (Ω := Ω) a b c i half smooth f W model n).injective
    rw [fibreLayer_transition, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact x.property n⟩
  left_inv s := Subtype.ext (funext fun n ↦ (fibreLayer (Ω := Ω) a b c i half smooth f W model n).symm_apply_apply _)
  right_inv x := Subtype.ext (funext fun n ↦ (fibreLayer (Ω := Ω) a b c i half smooth f W model n).apply_symm_apply _)

def stalkGalois (g : Ω ≃ₐ[F] Ω) (s : C) : C :=
  let u := (AffineEtaleStalk.pointMap f g).sheafFiber (A := Type)
  ⟨fun n ↦ u.app (T n) (s.val n), fun n ↦
    (u.naturality_apply (D n) (s.val (n+1))).symm.trans (congrArg (u.app (T n)) (s.property n))⟩

/-- Equivariance on the whole inverse limit. The right hand side
is precisely the integral representation used in the trace and duality
calculations for the elliptic pencil. -/
theorem tateStalk_galois (g : Ω ≃ₐ[F] Ω) (s : C) :
    tateStalk a b c i half smooth f W model (stalkGalois a b c i half smooth f g s) =
      pointTateAction W g (tateStalk a b c i half smooth f W model s) := by
  apply Subtype.ext
  funext n
  exact Subtype.ext (fibreLayer_galois a b c i half smooth f W model g n (s.val n))

end DimensionGrowth.EllipticHalving
