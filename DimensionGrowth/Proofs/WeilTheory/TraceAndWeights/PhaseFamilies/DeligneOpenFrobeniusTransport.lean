/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticPermutationTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.UnderivedExtensionByZeroPasting
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ExtensionByZeroToDirectImageMono

/-! Extending a geometric Frobenius comparison by zero to the common
arithmetic compactification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (Λ : Type) [CommRing Λ] {k : Type} [Field k] [Fintype k]
  {X Y : Over (Spec (.of k))} (j : X ⟶ Y) [IsOpenImmersion j.left]
  (Ω : Type) [Field Ω] [Algebra k Ω]
local notation "a" S:arg => fieldBaseChangeProj S Ω
local notation "j₀" => fieldBaseChangeMap j Ω
local notation "sq" => isPullback_fieldBaseChangeMap j Ω
local notation "pf" i:arg => etaleModuleDirectImage.{0,0} Λ i
local notation "pb" i:arg => etaleModuleInverseImage.{0,0} Λ i
local notation "ex" i:arg => etaleModuleExtensionByZero.{0,0} Λ i
local instance : IsOpenImmersion (fieldBaseChangeMap j Ω) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_fieldBaseChangeMap j Ω).flip inferInstance
local notation "ε" => etaleModuleInverseImageExtensionByZeroIso.{0,0} Λ (sq).flip
local notation "incl" u:arg => etaleModuleExtensionByZeroToDirectImage.{0,0} Λ u
local notation "P" => pb (a X)
local notation "I" => (ex j.left) ⋙ (pb (a Y))
local notation "β" => etaleModuleBaseChange Λ j.left (j₀) (a Y) (a X) (fieldBaseChangeMap_comp_fst j Ω)

def openExtensionInclusion (G : EtaleModules.{0,0} Λ X.left) : (I).obj G ⟶ (pf (j₀)).obj ((P).obj G) :=
  (ε).inv.app G ≫ (incl (j₀)).app ((P).obj G)

omit [Fintype k] in
theorem openExtensionInclusion_mono (G : EtaleModules.{0,0} Λ X.left) :
    Mono (openExtensionInclusion Λ j Ω G) := by
  let i := (ε).app G
  let u := (incl (j₀)).app ((P).obj G)
  have hu : Mono u := mono_etaleModuleExtensionByZeroToDirectImage_app.{0} Λ (j₀) ((P).obj G)
  change Mono (i.inv ≫ u)
  exact mono_comp i.inv u

set_option maxHeartbeats 900000 in
omit [Fintype k] in
private theorem openExtensionInclusion_eq (G : EtaleModules.{0,0} Λ X.left) :
    openExtensionInclusion Λ j Ω G = (pb (a Y)).map ((incl j.left).app G) ≫ (β).app G :=
  (ExtensionByZeroPasting.map_extensionByZeroToDirectImage_comp_baseChange Λ (sq).flip G).symm

def geometricOpenExtensionMap {G H : EtaleModules.{0,0} Λ X.left} (v : (P).obj G ⟶ (P).obj H) :
    (I).obj G ⟶ (I).obj H :=
  (ε).inv.app G ≫ (ex (j₀)).map v ≫ (ε).hom.app H

omit [Fintype k] in
theorem geometricOpenExtensionMap_comp {G H K : EtaleModules.{0,0} Λ X.left}
    (v : (P).obj G ⟶ (P).obj H) (w : (P).obj H ⟶ (P).obj K) :
    geometricOpenExtensionMap Λ j Ω (v ≫ w) = geometricOpenExtensionMap Λ j Ω v ≫ geometricOpenExtensionMap Λ j Ω w := by
  simp only [geometricOpenExtensionMap,Functor.map_comp,Category.assoc,Iso.hom_inv_id_app_assoc]

def geometricOpenExtensionIso {G H : EtaleModules.{0,0} Λ X.left} (v : (P).obj G ≅ (P).obj H) :
    (I).obj G ≅ (I).obj H :=
  ((ε).app G).symm ≪≫ (ex (j₀)).mapIso v ≪≫ (ε).app H

omit [Fintype k] in
theorem geometricOpenExtensionMap_inclusion {G H : EtaleModules.{0,0} Λ X.left} (v : (P).obj G ⟶ (P).obj H) :
    geometricOpenExtensionMap Λ j Ω v ≫ openExtensionInclusion Λ j Ω H =
      openExtensionInclusion Λ j Ω G ≫ (pf (j₀)).map v := by
  simp only [geometricOpenExtensionMap,openExtensionInclusion,Category.assoc,Iso.hom_inv_id_app_assoc]
  rw [(incl (j₀)).naturality v]

omit [Fintype k] in
theorem geometricOpenExtensionMap_arithmetic {G H : EtaleModules.{0,0} Λ X.left} (v : G ⟶ H) :
    geometricOpenExtensionMap Λ j Ω ((P).map v) = (I).map v := by
  have h := (ε).hom.naturality v
  change (ex (j₀)).map ((P).map v) ≫ _ = _ ≫ (I).map v at h
  rw [geometricOpenExtensionMap,h,Iso.inv_hom_id_app_assoc]

variable (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e)
local notation "F" S:arg => geometricFrobeniusBaseChange S Ω p e card
local notation "η" S:arg => frobeniusBaseChangeTwist.{0,0} Λ S Ω p e card
local notation "τ" => directImageTwistTransfer.{0,0} Λ (j₀) (F X) (F Y)
  (geometricFrobeniusBaseChange_comp_fieldBaseChangeMap j p e card Ω)
private theorem inclusion_frobenius (G : EtaleModules.{0,0} Λ X.left) :
    openExtensionInclusion Λ j Ω G ≫ (pf (j₀)).map ((η X).app G) ≫ (τ).app ((P).obj G) =
      (η Y).app ((ex j.left).obj G) ≫ (pf (F Y)).map (openExtensionInclusion Λ j Ω G) := by
  rw [openExtensionInclusion_eq]
  have q := etaleModuleBaseChange_comp_frobeniusBaseChangeTwist Λ j p e card Ω G
  have t := (η Y).naturality ((incl j.left).app G)
  change (pb (a Y)).map _ ≫ _ = _ ≫ (pf (F Y)).map ((pb (a Y)).map _) at t
  rw [Category.assoc,q,← Category.assoc,t,Category.assoc,Functor.map_comp]

private theorem ambientTwistChase {C D : Type*} [Category* C] [Category* D]
    (J : C ⥤ D) (Fo : C ⥤ C) (T : D ⥤ D) (transfer : Fo ⋙ J ⟶ J ⋙ T)
    {G H : C} {A B : D} (iG : A ⟶ J.obj G) (iH : B ⟶ J.obj H) [Mono (T.map iH)]
    (sG : G ⟶ Fo.obj G) (sH : H ⟶ Fo.obj H) (fG : A ⟶ T.obj A) (fH : B ⟶ T.obj B)
    (hG : iG ≫ J.map sG ≫ transfer.app G = fG ≫ T.map iG)
    (hH : iH ≫ J.map sH ≫ transfer.app H = fH ≫ T.map iH)
    (v : G ⟶ H) (b : G ⟶ G) (V : A ⟶ B) (d : A ⟶ A)
    (hV : V ≫ iH = iG ≫ J.map v) (hd : d ≫ iG = iG ≫ J.map b)
    (hv : v ≫ sH = b ≫ sG ≫ Fo.map v) : V ≫ fH = d ≫ fG ≫ T.map V := by
  apply (cancel_mono (T.map iH)).mp
  have n := transfer.naturality v
  change J.map (Fo.map v) ≫ _ = _ ≫ T.map (J.map v) at n
  simp only [Category.assoc,← T.map_comp]
  rw [← hH,hV,T.map_comp,← Category.assoc fG,← hG]
  simp only [Category.assoc]
  rw [← Category.assoc V,hV,Category.assoc,← J.map_comp_assoc,hv]
  simp only [J.map_comp,Category.assoc]
  rw [n,← Category.assoc d,hd,Category.assoc]

/-- A descent square on the open transports to the extension by zero on
the arithmetic ambient scheme, including an arithmetic endomorphism. -/
theorem geometricOpenExtensionMap_frobenius {G H : EtaleModules.{0,0} Λ X.left}
    (v : (P).obj G ⟶ (P).obj H) (b : G ⟶ G)
    (rel : v ≫ (η X).app H = (P).map b ≫ (η X).app G ≫ (pf (F X)).map v) :
    geometricOpenExtensionMap Λ j Ω v ≫ (η Y).app ((ex j.left).obj H) =
      (I).map b ≫ (η Y).app ((ex j.left).obj G) ≫ (pf (F Y)).map (geometricOpenExtensionMap Λ j Ω v) := by
  have := openExtensionInclusion_mono Λ j Ω H
  have hb := geometricOpenExtensionMap_inclusion Λ j Ω ((P).map b)
  rw [geometricOpenExtensionMap_arithmetic] at hb
  exact ambientTwistChase (pf (j₀)) (pf (F X)) (pf (F Y)) (τ) _ _
    _ _ _ _ (inclusion_frobenius Λ j Ω p e card G) (inclusion_frobenius Λ j Ω p e card H)
    v ((P).map b) _ _ (geometricOpenExtensionMap_inclusion Λ j Ω v) hb rel

end DimensionGrowth.Deligne
