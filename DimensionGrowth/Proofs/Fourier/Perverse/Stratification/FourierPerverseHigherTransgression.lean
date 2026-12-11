/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseBoundaryTransgression
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ExtOfComplementDirectImage

/-! Transgression for the first positive cohomology of an open direct image.
The extension class is independent of the test sheaf on the boundary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem cyclesShift {C : Type*} [Category C] [Abelian C] [HasExt.{1} C]
    (K : CochainComplex C ℕ) (n : ℕ) (low : ∀ i, 0 < i → i ≤ n → IsZero (K.homology i)) :
    ∃ t : Ext.{1} (K.cycles n) (K.cycles 0) n,
      ∀ (P : C), (∀ j r, Subsingleton (Ext.{1} P (K.X j) r)) → ∀ a b (h : a+n=b),
        Function.Bijective (fun z : Ext.{1} P (K.cycles n) a ↦ z.comp t h) := by
  induction n with
  | zero =>
    refine ⟨Ext.mk₀ (𝟙 _),fun P _ a b eq ↦ ?_⟩
    simp only [Nat.add_zero] at eq
    subst b
    constructor
    · intro x y h
      simpa only [Ext.comp_mk₀_id] using h
    · exact fun y ↦ ⟨y,Ext.comp_mk₀_id _⟩
  | succ n ih =>
    obtain ⟨t,bij⟩ := ih (fun i pos hi ↦ low i pos (by omega))
    let S := Ext.cyclesShortComplex_shortExact K n (low _ (by omega) le_rfl)
    refine ⟨S.extClass.comp t (by omega),fun P acyc a b eq ↦ ?_⟩
    have decomp : (fun z : Ext.{1} P (K.cycles (n+1)) a ↦ z.comp (S.extClass.comp t (show 1+n=n+1 by omega)) eq) =
        (fun z : Ext.{1} P (K.cycles n) (a+1) ↦ z.comp t (show a+1+n=b by omega)) ∘
        (fun z : Ext.{1} P (K.cycles (n+1)) a ↦ z.comp S.extClass (rfl : a+1=a+1)) := by
      funext z
      exact (Ext.comp_assoc z S.extClass t rfl (by omega) (by omega)).symm
    rw [decomp]
    exact (bij P acyc (a+1) b (by omega)).comp
      (Ext.bijective_comp_extClass_of_subsingleton S P (acyc n) rfl)

private theorem acyclic_middle_of_connecting {C : Type*} [Category C] [Abelian C] [HasExt.{1} C]
    {S : ShortComplex C} (h : S.ShortExact) (P : C) (zero : Subsingleton (Ext.{1} P S.X₂ 0))
    (bij : ∀ r, Function.Bijective (fun x : Ext.{1} P S.X₃ r ↦ x.comp h.extClass (rfl : r+1=r+1))) :
    ∀ r, Subsingleton (Ext.{1} P S.X₂ r) := by
  intro r
  cases r with
  | zero => exact zero
  | succ r =>
    apply subsingleton_of_forall_eq 0
    intro y
    have zg : y.comp (Ext.mk₀ S.g) (add_zero _) = 0 := by
      apply (bij (r+1)).1
      simp only [Ext.comp_assoc_of_second_deg_zero,h.comp_extClass,Ext.comp_zero,Ext.zero_comp]
    obtain ⟨x,hx⟩ := Ext.covariant_sequence_exact₂ P h y zg
    obtain ⟨z,hz⟩ := (bij r).2 x
    rw [← hx,← hz]
    simp only [Ext.comp_assoc_of_third_deg_zero,h.extClass_comp,Ext.comp_zero]

private theorem higherHomology_of_acyclicCycles {C : Type*} [Category C] [Abelian C] [HasExt.{1} C]
    (K : CochainComplex C ℕ) (P : C) (acyc : ∀ j r, Subsingleton (Ext.{1} P (K.X j) r))
    (b : ℕ) (base : ∀ r, Subsingleton (Ext.{1} P (K.cycles b) r)) (m : ℕ) (le : b ≤ m)
    (low : ∀ j, b < j → j ≤ m → IsZero (K.homology j)) :
    Subsingleton (Ext.{1} P (K.homology (m+1)) 0) := by
  have step (j : ℕ) (hj : b ≤ j) (last : j ≤ m) : ∀ r, Subsingleton (Ext.{1} P (K.cycles j) r) := by
    induction j, hj using Nat.le_induction with
    | base => exact base
    | succ j hj ih =>
      intro r
      let S := Ext.cyclesShortComplex_shortExact K j (low _ (by omega) last)
      have := ih (by omega) (r+1)
      exact (Ext.bijective_comp_extClass_of_subsingleton S P (acyc j) (rfl : r+1=r+1)).1.subsingleton
  let g := K.toCycles m (m+1)
  let L := Ext.twoExtensionLeft_shortExact _ _ _ (Ext.cyclesShortComplex_exact K m)
  have ex : (ShortComplex.mk g (K.homologyπ (m+1)) (K.toCycles_comp_homologyπ m (m+1))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel m (m+1) (CochainComplex.prev_nat_succ m))
  let R := Ext.twoExtensionRight_shortExact g (K.homologyπ (m+1)) _ ex
  have := step m le le_rfl 2
  have : Subsingleton (Ext.{1} P (Limits.image g) 1) :=
    (Ext.bijective_comp_extClass_of_subsingleton L P (acyc m) (rfl : 1+1=2)).1.subsingleton
  have hZ : Subsingleton (Ext.{1} P (K.cycles (m+1)) 0) :=
    let := acyc (m+1) 0
    (Ext.postcomp_mk₀_injective_of_mono P (K.iCycles (m+1))).subsingleton
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨x,hx⟩ := Ext.covariant_sequence_exact₃ P R y (rfl : 0+1=1) (Subsingleton.elim _ _)
  rw [← hx,hZ.elim x 0,Ext.zero_comp]

private theorem complexTransgression {C : Type*} [Category C] [Abelian C] [HasExt.{1} C]
    (K : CochainComplex C ℕ) (n : ℕ) (low : ∀ i, 0 < i → i ≤ n → IsZero (K.homology i)) :
    ∃ t : Ext.{1} (K.homology (n+1)) (K.cycles 0) (n+2),
      ∀ (P : C), (∀ j r, Subsingleton (Ext.{1} P (K.X j) r)) →
        Function.Bijective (fun z : Ext.{1} P (K.homology (n+1)) 0 ↦ z.comp t (zero_add _)) ∧
        ((∀ a, Function.Bijective (fun z : Ext.{1} P (K.homology (n+1)) a ↦ z.comp t rfl)) →
          ∀ m, n+1 ≤ m → (∀ j, n+1 < j → j ≤ m → IsZero (K.homology j)) →
            Subsingleton (Ext.{1} P (K.homology (m+1)) 0)) := by
  obtain ⟨s,bij⟩ := cyclesShift K n low
  let g := K.toCycles n (n+1)
  let h := K.homologyπ (n+1)
  have eh : (ShortComplex.mk g h (K.toCycles_comp_homologyπ n (n+1))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel n (n+1) (CochainComplex.prev_nat_succ n))
  let L := Ext.twoExtensionLeft_shortExact _ _ _ (Ext.cyclesShortComplex_exact K n)
  let R := Ext.twoExtensionRight_shortExact g h _ eh
  let v := R.extClass.comp L.extClass (rfl : 1+1=2)
  refine ⟨v.comp s (by omega),fun P acyc ↦ ?_⟩
  have hc : Subsingleton (Ext.{1} P (K.cycles (n+1)) 0) :=
    let := acyc (n+1) 0
    (Ext.postcomp_mk₀_injective_of_mono P (K.iCycles (n+1))).subsingleton
  have right : Function.Injective (fun a : Ext.{1} P (K.homology (n+1)) 0 ↦ a.comp R.extClass (rfl : 0+1=1)) := by
    intro a b eq
    have z : (a-b).comp R.extClass (rfl : 0+1=1) = 0 := by
      rw [sub_eq_add_neg,Ext.add_comp,Ext.neg_comp]
      exact add_neg_eq_zero.mpr eq
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₃ P R (a-b) rfl z
    rw [hc.elim y 0,Ext.zero_comp] at hy
    exact sub_eq_zero.mp hy.symm
  let L' := Ext.twoExtensionLeft_shortExact _ _ _ (Ext.cyclesShortComplex_exact K (n+1))
  have hc₁ : Subsingleton (Ext.{1} P (K.cycles (n+1)) 1) := by
    have := acyc (n+2) 0
    have : Subsingleton (Ext.{1} P (Limits.image (K.toCycles (n+1) (n+2))) 0) := by
      apply (Ext.postcomp_mk₀_injective_of_mono P
        (Limits.image.ι (K.toCycles (n+1) (n+2)) ≫ K.iCycles (n+2))).subsingleton
    exact (Ext.bijective_comp_extClass_of_subsingleton L' P (acyc (n+1)) (rfl : 0+1=1)).2.subsingleton
  have rightBij : Function.Bijective (fun a : Ext.{1} P (K.homology (n+1)) 0 ↦ a.comp R.extClass (rfl : 0+1=1)) :=
    ⟨right,fun y ↦ Ext.covariant_sequence_exact₁ P R y (hc₁.elim _ _) rfl⟩
  have both := ((bij P acyc 2 (n+2) (by omega)).comp
    (Ext.bijective_comp_extClass_of_subsingleton L P (acyc n) (rfl : 1+1=2))).comp rightBij
  constructor
  · simpa only [Function.comp_def, v, Ext.comp_assoc _ R.extClass L.extClass (rfl : 0+1=1) rfl rfl,
      Ext.comp_assoc _ _ s (rfl : 0+2=2) (show 2+n=n+2 by omega) (show 0+2+n=n+2 by omega)] using both
  · intro all m le low'
    apply higherHomology_of_acyclicCycles K P acyc (n+1) _ m le low'
    apply acyclic_middle_of_connecting R P hc
    intro a
    let post := fun w : Ext.{1} P (Limits.image g) (a+1) ↦
      (w.comp L.extClass (rfl : a+1+1=a+2)).comp s (show (a+2)+n=a+(n+2) by omega)
    have bj : Function.Bijective post := (bij P acyc (a+2) (a+(n+2)) (by omega)).comp
      (Ext.bijective_comp_extClass_of_subsingleton L P (acyc n) (rfl : a+1+1=a+2))
    apply (bj.of_comp_iff' _).mp
    simpa only [post,Function.comp_def, v,
      Ext.comp_assoc _ R.extClass L.extClass (rfl : a+1=a+1) rfl rfl,
      Ext.comp_assoc _ _ s (rfl : a+2=a+2) (show 2+n=n+2 by omega) (show a+2+n=a+(n+2) by omega)] using all a


variable (N : ℕ) {Z U X : Scheme.{0}} (i : Z ⟶ X) (j : U ⟶ X) [IsOpenImmersion j]
  (comp : Set.range j.base = (Set.range i.base)ᶜ)
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (ZMod N) f

include comp in
/-- If the intervening positive direct images vanish, the first remaining
one represents the boundary Hom functor. If its transgression also gives
the higher Ext bijections, every later boundary-supported direct image vanishes. -/
theorem exists_higherBoundaryTransgression_withVanishing (F : EtaleModules.{0,0} (ZMod N) U)
    (A : EtaleModules.{0,0} (ZMod N) X) (e₀ : (D j).obj F ≅ A) (n : ℕ)
    (low : ∀ i, 0 < i → i ≤ n → IsZero (((D j).rightDerived i).obj F)) :
    ∃ t : Ext.{1} (((D j).rightDerived (n+1)).obj F) A (n+2),
      (∀ G : EtaleModules.{0,0} (ZMod N) Z, Function.Bijective
        (fun f : (D i).obj G ⟶ ((D j).rightDerived (n+1)).obj F ↦ (Ext.mk₀ f).comp t (zero_add _))) ∧
      ((∀ (G : EtaleModules.{0,0} (ZMod N) Z) (a : ℕ), Function.Bijective
        (fun z : Ext.{1} ((D i).obj G) (((D j).rightDerived (n+1)).obj F) a ↦ z.comp t rfl)) →
        (∀ b, n+1 < b → ∃ G : EtaleModules.{0,0} (ZMod N) Z,
          Nonempty ((D i).obj G ≅ ((D j).rightDerived b).obj F)) →
        ∀ b, n+1 < b → IsZero (((D j).rightDerived b).obj F)) := by
  let B := injectiveResolution F
  let K := ((D j).mapHomologicalComplex (ComplexShape.up ℕ)).obj B.cocomplex
  have dz : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := by
    rw [CochainComplex.prev_nat_zero]
    exact K.shape _ _ (by simp)
  let ez := K.isoHomologyπ _ 0 rfl dz ≪≫ (B.isoRightDerivedObj (D j) 0).symm ≪≫
    (D j).rightDerivedZeroIsoSelf.app F ≪≫ e₀
  let eh := B.isoRightDerivedObj (D j) (n+1)
  obtain ⟨t,ht⟩ := complexTransgression K n (fun i pos le ↦
    (low i pos le).of_iso (B.isoRightDerivedObj (D j) i).symm)
  let v := t.comp (Ext.mk₀ ez.hom) (add_zero _)
  let τ := (Ext.mk₀ eh.hom).comp v (zero_add _)
  have acyc (G : EtaleModules.{0,0} (ZMod N) Z) (q r : ℕ) : Subsingleton (Ext.{1} ((D i).obj G) (K.X q) r) :=
    subsingleton_ext_etaleModuleDirectImage_of_injective (ZMod N) i j comp G (B.cocomplex.X q) r
  refine ⟨τ,?_,?_⟩
  · intro G
    have h := ht ((D i).obj G) (acyc G)
    have bij : Function.Bijective (fun f : (D i).obj G ⟶ ((D j).rightDerived (n+1)).obj F ↦ f ≫ eh.hom) :=
      ⟨fun _ _ eq ↦ (cancel_mono eh.hom).mp eq,fun g ↦ ⟨g ≫ eh.inv,by simp⟩⟩
    have all := (((bijective_comp_mk₀_iso (P := (D i).obj G) ez (n+2)).comp h.1).comp
      (Ext.mk₀_bijective _ _)).comp bij
    simpa only [τ,Function.comp_def,v,Ext.mk₀_comp_mk₀_assoc,Ext.comp_assoc_of_second_deg_zero,
      Ext.comp_assoc_of_third_deg_zero,Ext.mk₀_comp_mk₀] using all
  · intro full supported b
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      intro high
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      obtain ⟨G,⟨e⟩⟩ := supported (m+1) high
      let P := (D i).obj G
      have fb (a : ℕ) : Function.Bijective (fun z : Ext.{1} P (K.homology (n+1)) a ↦ z.comp t rfl) := by
        have src := bijective_comp_mk₀_iso (P := P) eh a
        have tgt := bijective_comp_mk₀_iso (P := P) ez (a+(n+2))
        apply (Function.Bijective.of_comp_iff' tgt _).mp
        apply (Function.Bijective.of_comp_iff _ src).mp
        simpa only [Function.comp_def,τ,v,Ext.comp_assoc_of_second_deg_zero,Ext.comp_assoc_of_third_deg_zero]
          using full G a
      have hs := (ht P (acyc G)).2 fb m (by omega) (fun r lo le ↦
        (ih r (by omega) lo).of_iso (B.isoRightDerivedObj (D j) r).symm)
      have : Subsingleton (Ext.{1} P (((D j).rightDerived (m+1)).obj F) 0) :=
        ⟨fun x y ↦ (bijective_comp_mk₀_iso (P := P) (B.isoRightDerivedObj (D j) (m+1)) 0).1 (hs.elim _ _)⟩
      have hHom : Subsingleton (P ⟶ ((D j).rightDerived (m+1)).obj F) := (Ext.mk₀_bijective _ _).1.subsingleton
      exact (IsZero.iff_id_eq_zero _).2 (by rw [← e.inv_hom_id,hHom.elim e.hom 0,comp_zero])

include comp in
/-- If the intervening positive direct images vanish, the first remaining
one represents on boundary sheaves the corresponding Ext of the ordinary
direct image, naturally in every boundary sheaf. -/
theorem exists_higherBoundaryTransgression (F : EtaleModules.{0,0} (ZMod N) U)
    (A : EtaleModules.{0,0} (ZMod N) X) (e₀ : (D j).obj F ≅ A) (n : ℕ)
    (low : ∀ i, 0 < i → i ≤ n → IsZero (((D j).rightDerived i).obj F)) :
    ∃ t : Ext.{1} (((D j).rightDerived (n+1)).obj F) A (n+2),
      ∀ G : EtaleModules.{0,0} (ZMod N) Z, Function.Bijective
        (fun f : (D i).obj G ⟶ ((D j).rightDerived (n+1)).obj F ↦ (Ext.mk₀ f).comp t (zero_add _)) := by
  obtain ⟨t,bij,_⟩ := exists_higherBoundaryTransgression_withVanishing N i j comp F A e₀ n low
  exact ⟨t,bij⟩


end DimensionGrowth.Fourier
