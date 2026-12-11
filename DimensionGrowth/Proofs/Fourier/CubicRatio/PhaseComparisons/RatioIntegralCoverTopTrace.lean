/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistIntegralCoverDual
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveTwoPunctures
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCharacterCover

/-! On an integral Artin–Schreier cover, equality of the two binary
compact top groups with F₂ makes the compact trace an isomorphism.
This eliminates every nontrivial additive character in that degree. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.RatioLeray
open EtaleCompactSections ArtinSchreierTwist DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local notation "L" T:arg R:arg => (constantSheaf (Scheme.smallEtaleTopology T) (ModuleCat.{0} R)).obj (ModuleCat.of R R)
local notation "H" j:arg R:arg q:arg => fourierCompactModuleFunctor j R q

private theorem scalarCard {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (q : ℕ)
    (S : Type) [Field S] [Finite S] [CharP S 2]
    (top : Nonempty (compactCohomology j (L U (ZMod 2)) q ≃+ ZMod 2)) :
    Nat.card ((H j S q).obj (L U S)) = Nat.card S := by
  obtain ⟨e⟩ := top
  let e₀ : constantCompactGroup j (ModuleCat.of (ZMod 2) (ZMod 2)) q ≃+ ZMod 2 := e
  let l : constantCompactGroup j (ModuleCat.of (ZMod 2) (ZMod 2)) q ≃ₗ[ZMod 2] ZMod 2 :=
    { e₀ with map_smul' := ZMod.map_smul e₀.toAddMonoidHom }
  have one : finrank S (constantCompactGroup j (ModuleCat.of S S) q) = 1 := by
    rw [constantCompact_rank j S _ q,l.finrank_eq]
    simp
  have := Module.finite_of_finrank_eq_succ one
  change Nat.card (constantCompactGroup j (ModuleCat.of S S) q) = _
  rw [Module.natCard_eq_pow_finrank (K:=S),one,pow_one]

/-- On any finite compactified model, the two binary top classes and
integrality of the covering chart kill the actual character cohomology. -/
theorem integralCover_characterZero_of_binaryTop {k A : Type} [Field k] [Fintype k]
    [CommRing A] [Algebra k A] [Nontrivial A] (r : A) [IsDomain (Cover k r)]
    {X Y : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (i : Spec (.of (Cover k r)) ⟶ Y) [IsOpenImmersion i] (g : Y ⟶ X) [IsFinite g]
    (sq : IsPullback (Spec.algebraMap A (Cover k r)) i j g) (q : ℕ)
    (down : Nonempty (compactCohomology j (L (Spec (.of A)) (ZMod 2)) q ≃+ ZMod 2))
    (up : Nonempty (compactCohomology i (L (Spec (.of (Cover k r))) (ZMod 2)) q ≃+ ZMod 2))
    (odd : ringChar k ≠ 2) (S : Type) [Field S] [Finite S] [CharP S 2] (ψ : AddChar k S) (nt : ψ ≠ 1) :
    IsZero ((H j S q).obj (characterSheaf r (finiteEtale_fibre k A r).1 ψ)) := by
  classical
  let et := (finiteEtale_fibre k A r).1
  let V := siteObject k r et
  let b := (finiteEtale_fibre k A r).2.some
  let _ : IsFinite V.hom := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (Module.Finite.of_basis b))
  obtain ⟨T,_,sur,sheet,enum⟩ := finiteEtaleBasisSheets et b
  let M := L (Spec (.of A)) S
  let e := permutationDirectImageIso S V sur sheet enum
  let tr := finiteCoverModuleTrace V sheet sur enum M
  let F := H j S q
  let a := F.map (finiteCoverModuleDiagonal V M)
  let v := F.map tr
  have card : (Fintype.card k : S) = 1 := by
    let _ : Algebra (ZMod 2) S := ZMod.algebra _ _
    have h : (Fintype.card k : ZMod 2) = 1 := (ZMod.natCast_mod (Fintype.card k) 2).symm.trans
      (by rw [FiniteField.odd_card_of_char_ne_two odd]; rfl)
    simpa only [map_natCast,map_one] using congrArg (algebraMap (ZMod 2) S) h
  have split : a ≫ v = 𝟙 _ := by
    change F.map _ ≫ F.map _ = _
    rw [← F.map_comp,finiteCoverModuleDiagonal_trace,Fintype.card_fin,←Nat.cast_smul_eq_nsmul S,card,one_smul,F.map_id]
  let E := (coverDirectImage (ModuleCat.{0} S) V).obj (M.over V)
  have sizes : Nat.card (F.obj E) = Nat.card S :=
    (Nat.card_congr (F.mapIso (geometricConstantDirectImageIso V S)).toLinearEquiv.toEquiv).trans
      ((Nat.card_congr (compactFiniteShapiro sq S q (L V.left S)).toEquiv).trans (scalarCard i q S up))
  have source := scalarCard j q S down
  have : Finite (F.obj M) := Nat.finite_of_card_ne_zero (source.trans_ne Nat.card_pos.ne')
  have : Finite (F.obj E) := Nat.finite_of_card_ne_zero (sizes.trans_ne Nat.card_pos.ne')
  let _ := Fintype.ofFinite (F.obj M)
  let _ := Fintype.ofFinite (F.obj E)
  have inj : Function.Injective a := Function.LeftInverse.injective (g:=v) (fun x ↦ ConcreteCategory.congr_hom split x)
  have bij := (Fintype.bijective_iff_injective_and_card a).mpr ⟨inj,by simpa only [←Nat.card_eq_fintype_card] using source.trans sizes.symm⟩
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr bij
  have eq : v = inv a := by rw [←cancel_epi a,split,IsIso.hom_inv_id]
  have : IsIso v := by rw [eq]; infer_instance
  have : IsIso (F.map tr) := this
  let rt := normalizedCharacterRetract r et ψ (card ▸ isUnit_one)
  let t := e.hom ≫ tr
  have kill := topTwistIntegralCover_toConstant_zero r et ψ nt (ModuleCat.of S S) (rt.i ≫ t)
  have : Mono (F.map t) := by
    change Mono (F.map (e.hom ≫ tr))
    rw [F.map_comp]
    infer_instance
  have zero : F.map rt.i = 0 := (cancel_mono (F.map t)).mp (by rw [← F.map_comp,kill,F.map_zero,zero_comp])
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← F.map_id,← rt.retract,F.map_comp,zero,zero_comp]

end DimensionGrowth.RatioLeray
