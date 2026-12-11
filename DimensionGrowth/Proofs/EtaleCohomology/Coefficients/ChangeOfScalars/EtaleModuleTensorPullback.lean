/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomTensor
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDeckStalkTransport
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import TauCeti.CategoryTheory.Sites.Pullback.Monoidal

/-! The inverse image of the tensor product of étale module sheaves on
the coefficient universe of the pencil. On a geometric stalk, pure
tensors of two germs from a common neighbourhood generate the tensor
product and give its canonical comparison. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open scoped TensorProduct
namespace DimensionGrowth.EtaleLinearHom
open EtaleCompactSections
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} {R : Type} [CommRing R]
local notation "A" => ModuleCat.{0} R
open Functor.OplaxMonoidal

def tensorSection (F G : ModSheaf Y R) {U : Y.Etale} (x : F.obj.obj (op U)) (y : G.obj.obj (op U)) :
    (F ⊗ G).obj.obj (op U) := (Sheaf.toTensorObj F G).app (op U) (x ⊗ₜ[R] y)

theorem tensorGerm (Φ : Y.smallEtaleTopology.Point.{0}) (F G : ModSheaf Y R) {U : Y.Etale}
    (v : Φ.fiber.obj U) (x : F.obj.obj (op U)) (y : G.obj.obj (op U)) :
    δ Φ.sheafFiber F G (Φ.toPresheafFiber U v (F ⊗ G).obj (tensorSection F G x y)) =
      Φ.toPresheafFiber U v F.obj x ⊗ₜ[R] Φ.toPresheafFiber U v G.obj y :=
  ConcreteCategory.congr_hom (Φ.toTensorObj_app_comp_toPresheafFiber_comp_δ F G U v) _

variable (f : X ⟶ Y)
local notation "u" => etaleBaseChange f
local notation "P" => arithmeticPullback f A
local notation "adj" => (u).sheafAdjunctionContinuous A Y.smallEtaleTopology X.smallEtaleTopology

abbrev pullSection (T : ModSheaf Y R) (U : Y.Etale) : T.obj.obj (op U) ⟶ ((P).obj T).obj.obj (op ((u).obj U)) :=
  ((adj).unit.app T).hom.app (op U)

theorem pullSection_tensor (F G : ModSheaf Y R) (U : Y.Etale) (x : F.obj.obj (op U)) (y : G.obj.obj (op U)) :
    (δ (P) F G).hom.app (op ((u).obj U)) (pullSection f (F ⊗ G) U (tensorSection F G x y)) =
      tensorSection ((P).obj F) ((P).obj G) (pullSection f F U x) (pullSection f G U y) :=
  ConcreteCategory.congr_hom ((u).toTensorObj_app_comp_unit_app_comp_sheafPullback_δ_app A
    Y.smallEtaleTopology X.smallEtaleTopology F G U) _

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale s
local notation "Ψ" => Scheme.pointSmallEtale (s ≫ f)
local notation "e" => arithmeticPointStalkIso («A» := A) s f (s ≫ f) rfl
local notation "lift" => arithmeticPointLift s f (s ≫ f) rfl

theorem pullSection_germ (F : ModSheaf Y R) (U : Y.Etale) (v : (Ψ).fiber.obj U) (x : F.obj.obj (op U)) :
    (e).inv.app F ((Ψ).toPresheafFiber U v F.obj x) =
      (Φ).toPresheafFiber ((u).obj U) (lift U v) ((P).obj F).obj (pullSection f F U x) :=
  ConcreteCategory.congr_hom ((Φ).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app
    (u) (arithmeticPointFiberIso s f (s ≫ f) rfl) A F U v) x

/-- Above a single geometric point the tensor comparison is the tensor
product of the two pullback identifications on stalks. -/
theorem pullbackTensor_stalk (F G : ModSheaf Y R) :
    IsIso ((Φ).sheafFiber.map (δ (P) F G)) := by
  let a := Functor.Monoidal.μIso (Ψ).sheafFiber F G
  let b := Functor.Monoidal.μIso (Φ).sheafFiber ((P).obj F) ((P).obj G)
  let h := (Φ).sheafFiber.map (δ (P) F G)
  let c := (e).inv.app (F ⊗ G)
  let w := ((e).app F).symm ⊗ᵢ ((e).app G).symm
  have eq : a.hom ≫ c ≫ h ≫ b.inv = w.hom := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    obtain ⟨U,v,x,y,rfl,rfl⟩ := commonGermRepresentatives (Ψ) F G x y
    let u' := (u).obj U
    let v' := lift U v
    let t := tensorSection F G x y
    have hg := tensorGerm (Ψ) F G v x y
    have ha : a.hom ((Ψ).toPresheafFiber U v F.obj x ⊗ₜ[R] (Ψ).toPresheafFiber U v G.obj y) =
        (Ψ).toPresheafFiber U v (F ⊗ G).obj t := by
      rw [← hg]
      exact Iso.inv_hom_id_apply a _
    change b.inv (h (c (a.hom _))) = (e).inv.app F _ ⊗ₜ[R] (e).inv.app G _
    rw [ha]
    change b.inv (h ((e).inv.app (F ⊗ G) _)) = _
    rw [pullSection_germ f s (F ⊗ G) U v t, pullSection_germ f s F U v x, pullSection_germ f s G U v y]
    have nat := ConcreteCategory.congr_hom ((Φ).toPresheafFiber_naturality (δ (P) F G).hom u' v')
      (pullSection f (F ⊗ G) U t)
    exact (congrArg (fun q ↦ b.inv q) nat).trans
      ((congrArg (fun z ↦ b.inv ((Φ).toPresheafFiber u' v' (((P).obj F) ⊗ ((P).obj G)).obj z))
        (pullSection_tensor f F G U x y)).trans
          (tensorGerm (Φ) ((P).obj F) ((P).obj G) v' (pullSection f F U x) (pullSection f G U y)))
  have : IsIso (a.hom ≫ c ≫ h ≫ b.inv) := eq ▸ inferInstanceAs (IsIso w.hom)
  have : IsIso (c ≫ h ≫ b.inv) := IsIso.of_isIso_comp_left a.hom _
  have : IsIso (h ≫ b.inv) := IsIso.of_isIso_comp_left c _
  exact IsIso.of_isIso_comp_right h b.inv

theorem pullbackTensor_isIso (F G : ModSheaf Y R) : IsIso (δ (P) F G) := by
  apply (geometricStalks_conservative.isIso_iff _).mpr
  intro x
  exact pullbackTensor_stalk f (geometricPoint x) F G

end DimensionGrowth.EtaleLinearHom
