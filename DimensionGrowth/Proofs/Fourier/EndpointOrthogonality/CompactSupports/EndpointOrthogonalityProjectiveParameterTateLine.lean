/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitParameterHigherSheaf
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveFiniteTateTrace

/-! On an arbitrary locally finite type parameter over an algebraically
closed field the actual second higher direct image contains a copy of the
geometric Tate group as a subsheaf. This includes every geometric point
of positive-dimensional nonreduced parameters. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "C" X:arg A:arg => (constantSheaf (Scheme.smallEtaleTopology X) Ab).obj A
variable (K : Type) [Field K] [IsAlgClosed K] {S : Scheme.{0}} (g : S ⟶ Spec (.of K))
local notation "T" => standardLineProjectiveCompactification K
local notation "f" => pullback.fst (T).p g
local notation "p" => pullback.snd (T).p g
local notation "P" => pullback (T).p g

private theorem etaleRationalTests [LocallyOfFiniteType g] (V : S.Etale) (ne : Nonempty V.left) :
    ∃ h : Spec (.of K) ⟶ V.left, h ≫ V.hom ≫ g = 𝟙 _ := by
  have : Etale V.hom := V.prop
  have : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace (V.hom ≫ g)
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty : (Set.univ : Set V.left).Nonempty) isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint (V.hom ≫ g) x hx,pointOfClosedPoint_comp (V.hom ≫ g) x hx⟩

variable (A : Ab) [Finite A] (m : ℕ) (unit : (m : K) ≠ 0) (ann : ∀ x : A, m • x = 0)
local notation "R₂" => (abelianEtalePush (p)).rightDerived 2

/-- Choose absolute Tate coordinates and extend the class over the entire
relative parameter. The codomain is the actual ordinary higher direct image. -/
@[no_expose] def projectiveTate_parameterMap :
    C S A ⟶ (R₂).obj (C (P) A) :=
  (constantSheaf S.smallEtaleTopology Ab).map (projectiveTate_finiteTrace K A m unit ann).inv ≫
    splitParameter_higherMap (T).p g (C (T).Xbar A) 2 ≫
    (R₂).map (arithmeticPullbackConstant Ab (f) A).hom

include unit ann in
/-- The geometric Tate classes form a constant subsheaf on the original
parameter, even before upper bounds or proper base change are known. -/
theorem projectiveTate_parameterMap_mono [LocallyOfFiniteType g] :
    Mono (projectiveTate_parameterMap K g A m unit ann) := by
  have := splitParameter_higherMap_mono (T).p g (C (T).Xbar A) 2 (etaleRationalTests K g)
  unfold projectiveTate_parameterMap
  infer_instance

variable {Λ : Type} [CommRing Λ] (N : ModuleCat.{0} Λ) [Finite N]
local notation "M" => ModuleCat.{0} Λ
local notation "U" => forget₂ M Ab
local notation "N₀" => (U).obj N
local notation "CM" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj N
variable (hm : ∀ x : N, m • x = 0)

include unit hm in
/-- The Tate class embeds the finite additive module into every actual
geometric stalk of the ordinary second direct image. -/
theorem projectiveTate_stalkEmbedding [LocallyOfFiniteType g] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) : ∃ a : N →+ ((Scheme.pointSmallEtale s).sheafFiber.obj
      (((push (p) Λ).rightDerived 2).obj (CM (P))) : ModuleCat Λ), Function.Injective a := by
  let V := ((push (p) Λ).rightDerived 2).obj (CM (P))
  let b := moduleHigherUnderlyingIso (p) (CM (P)) 2 ≪≫
    (R₂).mapIso (constantUnderlyingAbelian (X := (P)) N)
  let u := projectiveTate_parameterMap K g (N₀) m unit hm
  have : Mono u := projectiveTate_parameterMap_mono K g (N₀) m unit hm
  let Φ := Scheme.pointSmallEtale s
  let a : (N₀) ⟶ (U).obj (Φ.sheafFiber.obj V) := (Φ.sheafFiberConstantSheafIso (N₀)).inv ≫
    Φ.sheafFiber.map u ≫ Φ.sheafFiber.map b.inv ≫ (Φ.sheafFiberCompIso (U)).hom.app V
  have : Mono a := by dsimp only [a]; infer_instance
  exact ⟨a.hom,(AddCommGrpCat.mono_iff_injective a).mp inferInstance⟩

variable (B : Type) [CommRing B] [Algebra K B]
local notation "S₀" => Spec (.of B)
local notation "g₀" => Spec.map (CommRingCat.ofHom (algebraMap K B))
local notation "W" => standardLineBaseCompactification K B (T)
local notation "H₂" => chartCompactHigherImage (W) Λ 2

private def compactTateAbelianIso :
    underlyingAbelian ((H₂).obj (CM (Spec (.of (Polynomial B))))) ≅
      ((abelianEtalePush (W).p).rightDerived 2).obj (C (W).Xbar (N₀)) := by
  let a := (H₂).mapIso (arithmeticPullbackConstant M (standardCompactLineProjection B) N).symm ≪≫
    standardLineRelative_compactEqProjective_pos K B (CM (S₀)) 1 ≪≫
    ((push (W).p Λ).rightDerived 2).mapIso (arithmeticPullbackConstant M (W).p N)
  exact (sheafCompose (S₀).smallEtaleTopology (U)).mapIso a ≪≫
    moduleHigherUnderlyingIso (W).p (CM (W).Xbar) 2 ≪≫
    ((abelianEtalePush (W).p).rightDerived 2).mapIso (constantUnderlyingAbelian (X := (W).Xbar) N)


/-- The affine line with finite constant module coefficients has the same
Tate subsheaf in its actual second compact higher direct image. -/
@[no_expose] def compactTate_parameterMap :
    C (S₀) (N₀) ⟶ underlyingAbelian ((H₂).obj (CM (Spec (.of (Polynomial B))))) :=
  projectiveTate_parameterMap K (g₀) (N₀) m unit hm ≫ (compactTateAbelianIso K N B).inv

include unit hm in
theorem compactTate_parameterMap_mono [LocallyOfFiniteType (g₀)] :
    Mono (compactTate_parameterMap K m unit N hm B) := by
  have := projectiveTate_parameterMap_mono K (g₀) (N₀) m unit hm
  unfold compactTate_parameterMap
  infer_instance

end DimensionGrowth.EndpointOrthogonality
