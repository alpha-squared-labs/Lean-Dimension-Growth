/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusCompactTwo
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseEtaleSheafTensorStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierLevelSheaf

/-! A finite locally constant module tensor a character line, with no
freeness requirement on the module over the finite coefficient ring. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  Stacks.EtaleCohomology Stacks.GroupCohomology
open scoped Stacks.DiscreteModuleTopology
namespace DimensionGrowth.RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
variable {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type} [CommRing A]
    (P : FiniteTypeContinuousModule.{0,1,1} A G) (χ : G →* Aˣ) (hc : IsOpen (χ.ker : Set G))
local notation "V" => P.obj.obj.obj.V
local notation "M" => finiteTypeContinuousModuleRepresentation A G P

@[expose] def ratioCharacterTwistAction : Representation A G (V) where
  toFun g := (χ g : A) • (M) g
  map_one' := by rw [map_one,map_one,Units.val_one,one_smul]
  map_mul' g h := by
    ext v
    simp only [map_mul,Units.val_mul,LinearMap.smul_apply,mul_apply_eq_comp,map_smul,smul_smul]
    rw [mul_comm (χ h:A)]

include hc in
theorem ratioCharacterTwist_continuous :
    (actionOfRepresentation A G (V) (ratioCharacterTwistAction P χ)).IsContinuous := by
  apply (isContinuous_actionOfRepresentation_iff _).mpr
  intro v
  let N := ratioCharacterTwistAction P χ
  have fixed : IsOpen {g : G | (M) g v = v} := isOpen_stabilizer A G P.obj v
  apply isOpen_iff_forall_mem_open.mpr
  intro g hg
  let L := (χ.ker : Set G) ∩ {h : G | (M) h v = v}
  refine ⟨(fun h ↦ g⁻¹*h) ⁻¹' L,?_,(hc.inter fixed).preimage (continuous_const.mul continuous_id),?_⟩
  · intro h ⟨hχ,hm⟩
    have k : N (g⁻¹*h) v = v := by
      change (χ (g⁻¹*h):A) • (M) (g⁻¹*h) v = v
      have h1 : χ (g⁻¹*h) = 1 := hχ
      rw [h1,Units.val_one,one_smul];exact hm
    change N h v = v
    rw [show h = g*(g⁻¹*h) by group,map_mul,mul_apply_eq_comp,k]
    exact hg
  · change g⁻¹*g ∈ (χ.ker : Set G) ∩ _
    rw [inv_mul_cancel]
    exact ⟨χ.ker.one_mem,by change (M) 1 v = v;rw [map_one,one_apply_eq_self]⟩

@[expose] def ratioCharacterTwistModule : FiniteTypeContinuousModule.{0,1,1} A G :=
  ⟨ofRepresentation (ratioCharacterTwistAction P χ) (ratioCharacterTwist_continuous P χ hc),P.property⟩

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj] (x : GeometricPoint X.obj)
variable [Finite A] (P' : FiniteTypeContinuousModule.{0,1,1} A (EtaleFundamentalGroup X.obj x))
    (θ : EtaleFundamentalGroup X.obj x →* Aˣ) (ht : IsOpen (θ.ker : Set (EtaleFundamentalGroup X.obj x)))
local notation "W" => P'.obj.obj.obj.V
local notation "N'" => ratioCharacterTwistModule P' θ ht
local notation "L" => lisseEtaleSheaf B X x A
local notation "C" => characterContinuousModule A θ ht

/-- The tensor with an actual represented character line is represented by
the scalar twist on the original finite module, also over nonreduced rings. -/
def ratioLisseCharacterTensorIso : (L).obj P' ⊗ (L).obj (C) ≅ (L).obj (N') := by
  let μ : (W) →ₗ[A] ULift.{1} A →ₗ[A] (W) := LinearMap.mk₂ A (fun (v : W) (a : ULift.{1} A) ↦ a.down • v)
    (fun v w a ↦ smul_add _ _ _) (fun b v a ↦ smul_comm _ _ _)
    (fun v a b ↦ add_smul _ _ _) (fun b v a ↦ mul_smul _ _ _)
  have equiv (g : EtaleFundamentalGroup X.obj x) (v : W) (a : ULift.{1} A) :
      μ ((P'.obj.obj.obj.ρ g).asHom.hom v) (((C).obj.obj.obj.ρ g).asHom.hom a) =
        (((N').obj.obj.obj.ρ g).asHom.hom (μ v a)) := by
    change ((θ g:A)*a.down) • _ = (θ g:A) • (finiteTypeContinuousModuleRepresentation A _ P' g (a.down • v))
    rw [map_smul,mul_smul]
    rfl
  have : IsIso (lisseEtaleSheafTensorHom B X x A (P:=P') (Q:=(C)) (R:=(N')) μ equiv) :=
    isIso_lisseEtaleSheafTensorHom B X x A (P:=P') (Q:=(C)) (R:=(N')) μ equiv
      (fun v ↦ ⟨v,ULift.up 1,one_smul A v⟩)
      (Nat.card_congr ((TensorProduct.congr (LinearEquiv.refl A (W)) (ULift.moduleEquiv (R:=A))).trans
        (TensorProduct.rid A (W))).toEquiv).le
  exact asIso (lisseEtaleSheafTensorHom B X x A (P:=P') (Q:=(C)) (R:=(N')) μ equiv)

end DimensionGrowth.RatioLeray
