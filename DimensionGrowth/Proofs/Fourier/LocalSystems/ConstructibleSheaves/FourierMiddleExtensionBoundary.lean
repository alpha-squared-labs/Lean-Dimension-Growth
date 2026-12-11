/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierMiddleExtensionTwist
import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperGlobalSections
import Mathlib.GroupTheory.Index

/-! The correction to first compact cohomology when the finite punctures
of an affine curve are filled by the ordinary direct image. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem firstCard_of_boundary {X : Scheme.{0}}
    {L : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{0})} (seq : L.ShortExact)
    (zero : Subsingleton (Sheaf.H.{0} L.X₂ 0)) (one : Subsingleton (Sheaf.H.{0} L.X₃ 1)) :
    Nat.card (Sheaf.H.{0} L.X₁ 1) = Nat.card (Sheaf.H.{0} L.X₃ 0) * Nat.card (Sheaf.H.{0} L.X₂ 1) := by
  let f := Sheaf.H.map.{0} L.f 1
  let δ := Sheaf.H.δ.{0} seq 0 1 rfl
  have sur : Function.Surjective f := fun x ↦ Sheaf.H.longSequence_exact₂ seq x (one.elim _ 0)
  have inj : Function.Injective δ := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₃ seq x rfl hx
    rw [← hy, zero.elim y 0, map_zero]
  have ker : f.ker = δ.range := AddSubgroup.ext fun x ↦
    (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₁'.{0} seq 0 1 rfl) x
  have card : Nat.card δ.range = Nat.card (Sheaf.H.{0} L.X₃ 0) :=
    (Nat.card_congr (AddEquiv.ofBijective δ.rangeRestrict
      ⟨fun x y h ↦ inj (congrArg Subtype.val h), δ.rangeRestrict_surjective⟩).toEquiv).symm
  calc
    _ = Nat.card f.ker * Nat.card (Sheaf.H.{0} L.X₂ 1) :=
      (AddSubgroup.card_ker_mul_card_of_surjective sur).symm
    _ = _ := by rw [ker, card]

variable {K S : Type} [Field K] [IsAlgClosed K] [Field S] {I : Type} [Finite I]
    {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (p : I → (Spec (.of K) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
local notation "ModS" => ModuleCat.{0} S
local notation "abF" => sheafCompose X.smallEtaleTopology (forget₂ ModS AddCommGrpCat.{0})
local notation "res" => etaleModuleOpenRestriction j S

/-- If the extension on the compactification has no global sections, the
first group on the punctured curve acquires exactly the product of its
boundary stalks, measured by cardinality. -/
theorem finitePuncture_firstCard (F : Sheaf X.smallEtaleTopology ModS)
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x : X, x ∉ Set.range j ↔ ∃ i, p i default = x)
    (zero : Subsingleton (Sheaf.H.{0} ((abF).obj F) 0)) :
    Nat.card (compactCohomology j ((res).obj F) 1) =
      Nat.card (∀ i, (((Scheme.pointSmallEtale (p i)).sheafFiber (A := ModS)).obj F : Type)) *
        Nat.card (Sheaf.H.{0} ((abF).obj F) 1) := by
  classical
  let := Fintype.ofFinite I
  let L := openLocalization j F
  let Q := (abF).obj L.X₃
  let Φ (i : I) := Scheme.pointSmallEtale (p i)
  let V (i : I) := (Φ i).sheafFiber.obj Q
  let B (i : I) := (Φ i).skyscraperSheaf (V i)
  have supp (x : X) (h : ∀ i, x ≠ p i default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj Q) := by
    have mem : x ∈ Set.range j := by
      by_contra hx
      obtain ⟨i,hi⟩ := (boundary x).mp hx
      exact h i hi.symm
    let P := Scheme.pointSmallEtale (geometricPoint x)
    exact ((forget₂ ModS AddCommGrpCat.{0}).map_isZero
      (openLocalization_zero_on_open j (geometricPoint x) F (by simpa using mem))).of_iso
        ((P.sheafFiberCompIso (forget₂ ModS AddCommGrpCat.{0})).app L.X₃)
  have := punctureGerms_isIso p Q distinct supp
  let e : Q ≅ ∏ᶜ B := asIso (punctureGerms p Q)
  let H := Sheaf.functorH.{0} X.smallEtaleTopology 0
  let t := IsTerminal.ofUniqueHom (fun T : X.Etale ↦ toBase T) (fun _ h ↦ eq_toBase h)
  have : PreservesLimit (Discrete.functor B) H := preservesProduct_of_preservesBiproduct H
  let sections := H.mapIso e ≪≫ PreservesProduct.iso H B ≪≫
    limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone (fun i ↦ H.obj (B i)))
  let atPoint (i : I) : H.obj (B i) ≃+ (((Φ i).sheafFiber (A := ModS)).obj F : Type) := by
    have := openLocalization_boundary_isIso j (p i) F ((boundary _).mpr ⟨i,rfl⟩)
    let stalk := ((Φ i).sheafFiberCompIso (forget₂ ModS AddCommGrpCat.{0})).app L.X₃ ≪≫
      (forget₂ ModS AddCommGrpCat.{0}).mapIso (asIso ((Φ i).sheafFiber.map L.g)).symm
    exact (Sheaf.H.equiv₀.{0} (B i) t).trans ((skyscraperBaseSection p V i).trans stalk.addCommGroupIsoToAddEquiv)
  have one : Subsingleton (Sheaf.H.{0} Q 1) :=
    ((Sheaf.functorH.{0} X.smallEtaleTopology 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
      (boundaryProduct_positiveCohomology Φ V 0)
  have eq := firstCard_of_boundary (EtaleLinearHom.shortExact_underlyingAbelian L (openLocalization_shortExact j F)) zero one
  exact eq.trans (congrArg (· * _) (Nat.card_congr
    (sections.addCommGroupIsoToAddEquiv.trans (AddEquiv.piCongrRight atPoint)).toEquiv))

section Middle
variable {W : Scheme.{0}} (u : U ⟶ W) [IsOpenImmersion u] (v : W ⟶ X) [IsOpenImmersion v]
    [PreirreducibleSpace U]

/-- The cardinality correction for the middle extension itself. Its stalks
at the added finite points and the vanishing outer boundary are taken on
the specified compactification. -/
theorem middleExtension_firstCard
    (outer : ∃ x ∈ closure (Set.range (u ≫ v)), x ∉ Set.range v)
    (F : Sheaf U.smallEtaleTopology ModS) {T : ObjectProperty ModS} (lisse : F.IsLocallyConstantIn U.smallEtaleTopology T)
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x : X, x ∉ Set.range (u ≫ v) ↔ ∃ i, p i default = x) :
    let J := (push u S).obj F
    let G := (extensionByZero v S).obj J
    Nat.card (compactCohomology (u ≫ v) F 1) =
      Nat.card (∀ i, (((Scheme.pointSmallEtale (p i)).sheafFiber (A := ModS)).obj G : Type)) *
        Nat.card (compactCohomology v J 1) := by
  let J := (push u S).obj F
  let G := (extensionByZero v S).obj J
  let H := extensionByZero (u ≫ v) S ⋙ sheafCompose X.smallEtaleTopology
    (forget₂ ModS AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} X.smallEtaleTopology 1
  let e := H.mapIso ((sharedOpen_restrictExtension u v J) ≪≫ curveOpenDirectImageRestriction u S F)
  have zero := middleExtension_compactZero u S v outer F lisse
  have eq := finitePuncture_firstCard (u ≫ v) p G distinct boundary zero
  exact (Nat.card_congr e.addCommGroupIsoToAddEquiv.symm.toEquiv).trans eq

/-- First compact ranks differ by the sum of the actual boundary stalk
dimensions. Finiteness of the open group suffices. -/
theorem middleExtension_firstRank [Finite S] [Fintype I]
    (outer : ∃ x ∈ closure (Set.range (u ≫ v)), x ∉ Set.range v)
    (F : Sheaf U.smallEtaleTopology ModS) {T : ObjectProperty ModS} (lisse : F.IsLocallyConstantIn U.smallEtaleTopology T)
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x : X, x ∉ Set.range (u ≫ v) ↔ ∃ i, p i default = x)
    (fin : Finite ((fourierCompactModuleFunctor (u ≫ v) S 1).obj F)) :
    let J := (push u S).obj F
    let G := (extensionByZero v S).obj J
    Module.finrank S ((fourierCompactModuleFunctor (u ≫ v) S 1).obj F) =
      (∑ i, Module.finrank S (((Scheme.pointSmallEtale (p i)).sheafFiber (A := ModS)).obj G)) +
        Module.finrank S ((fourierCompactModuleFunctor v S 1).obj J) := by
  classical
  let J := (push u S).obj F
  let G := (extensionByZero v S).obj J
  let V (i : I) := ((Scheme.pointSmallEtale (p i)).sheafFiber (A := ModS)).obj G
  let L := (fourierCompactModuleFunctor (u ≫ v) S 1).obj F
  let H := (fourierCompactModuleFunctor v S 1).obj J
  have eq : Nat.card L = Nat.card (∀ i, V i) * Nat.card H := middleExtension_firstCard p u v outer F lisse distinct boundary
  have nz : Nat.card (∀ i, V i) * Nat.card H ≠ 0 := eq ▸ Nat.card_pos.ne'
  have : Finite (∀ i, V i) := Nat.finite_of_card_ne_zero (left_ne_zero_of_mul nz)
  have : Finite H := Nat.finite_of_card_ne_zero (right_ne_zero_of_mul nz)
  have (i : I) : Finite (V i) := Finite.of_surjective (fun f : ∀ t, V t ↦ f i) (Function.surjective_eval (β := fun t ↦ (V t : Type)) i)
  let := Fintype.ofFinite S
  have card : 1 < Nat.card S := by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := S)
  apply Nat.pow_right_injective card
  change Nat.card S ^ Module.finrank S L = Nat.card S ^ ((∑ i, Module.finrank S (V i)) + Module.finrank S H)
  rw [pow_add, ← Module.finrank_pi_fintype (M := fun t ↦ (V t : Type)) S]
  exact (Module.natCard_eq_pow_finrank (K := S) (V := L)).symm.trans (eq.trans (congrArg₂ (· * ·)
    (Module.natCard_eq_pow_finrank (K := S) (V := ∀ i, V i)) (Module.natCard_eq_pow_finrank (K := S) (V := H))))

end Middle

end DimensionGrowth.Fourier
