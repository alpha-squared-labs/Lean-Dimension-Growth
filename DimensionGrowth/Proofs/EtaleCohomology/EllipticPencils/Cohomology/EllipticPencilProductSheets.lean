/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationDirectImage

/-! Local sheet enumerations on the actual product of the nonzero
two-torsion chart and the additive torsor. The base of the pencil may
be extended without requiring the new coefficient field to be finite. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace DimensionGrowth.EtaleCompactSections
open AffineEtaleStalk
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite free étale algebra admits a sheet enumeration of exactly
its given rank on a single surjective finite étale neighbourhood. -/
theorem finiteEtaleBasisSheets {A B : Type} [CommRing A] [Nontrivial A] [CommRing B] [Algebra A B]
    (et : Algebra.Etale A B) {n : ℕ} (basis : Module.Basis (Fin n) A B) :
    ∃ (T : (Spec (.of A)).Etale) (_ : IsFinite T.hom) (_ : Function.Surjective T.hom)
      (sheet : Fin n → (T ⟶ siteObject A B et)), enumeratesCoverSheets _ sheet := by
  let : Module.Free A B := Module.Free.of_basis basis
  let : Module.Finite A B := Module.Finite.of_basis basis
  obtain ⟨D,_,_,_,_,etD,split⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale
    (Module.rankAtStalk_eq_finrank_of_free (R := A) (M := B))
  let : Nontrivial D := (FaithfulSMul.algebraMap_injective A D).nontrivial
  obtain ⟨l,⟨f⟩⟩ := split.nonempty_algEquiv_fun
  have dim := f.toLinearEquiv.finrank_eq
  rw [Module.finrank_eq_card_basis (basis.baseChange D), Module.finrank_eq_card_basis (Pi.basisFun D (Fin l)),
    Fintype.card_fin, Fintype.card_fin] at dim
  subst l
  refine ⟨siteObject A D etD, ?_, PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := D),
    fun i ↦ siteMap et etD (sheetSection f i), fun s y ↦ sheetSection_geometricPoints f et etD (geometricPoint s) y⟩
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A D))).mpr (RingHom.finite_algebraMap.mpr inferInstance)

variable {S : Scheme.{0}} {V Z T W : S.Etale} {I J : Type}
  (a : I → (T ⟶ V)) (b : J → (W ⟶ Z))

/-- Paired sections retain both labels after passing to the product
of the trivializing covers. -/
theorem productEnumeratesCoverSheets (ha : enumeratesCoverSheets V a) (hb : enumeratesCoverSheets Z b) :
    enumeratesCoverSheets (V ⨯ Z) (fun i : I × J ↦ prod.map (a i.1) (b i.2)) := by
  intro s y
  let Φ := Scheme.pointSmallEtale (geometricPoint s)
  let x := Φ.fiber.map (prod.fst : T ⨯ W ⟶ T) y
  let z := Φ.fiber.map (prod.snd : T ⨯ W ⟶ W) y
  let A := Equiv.ofBijective _ (ha s x)
  let B := Equiv.ofBijective _ (hb s z)
  let e := (A.prodCongr B).trans (coverPointProduct Φ V Z).symm
  have eq (i : I × J) : Φ.fiber.map (prod.map (a i.1) (b i.2)) y = e i := by
    apply (coverPointProduct Φ V Z).injective
    rw [coverPointProduct_apply]
    change (_, _) = coverPointProduct Φ V Z ((coverPointProduct Φ V Z).symm _)
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · change Φ.fiber.map prod.fst (Φ.fiber.map (prod.map (a i.1) (b i.2)) y) = Φ.fiber.map (a i.1) (Φ.fiber.map prod.fst y)
      rw [← Functor.map_comp_apply, prod.map_fst, Functor.map_comp_apply]
    · change Φ.fiber.map prod.snd (Φ.fiber.map (prod.map (a i.1) (b i.2)) y) = Φ.fiber.map (b i.2) (Φ.fiber.map prod.snd y)
      rw [← Functor.map_comp_apply, prod.map_snd, Functor.map_comp_apply]
  exact (funext eq).symm ▸ e.bijective

theorem productSheetNeighbourhood (T W : S.Etale) [IsFinite T.hom] [IsFinite W.hom]
    (ht : Function.Surjective T.hom) (hw : Function.Surjective W.hom) :
    IsFinite (T ⨯ W).hom ∧ Function.Surjective (T ⨯ W).hom := by
  let p := (prod.fst : T ⨯ W ⟶ T)
  have : IsFinite p.left := MorphismProperty.of_isPullback (P := @IsFinite) (coverProduct_isPullback T W).flip inferInstance
  have : Surjective W.hom := ⟨hw⟩
  have : Surjective p.left := MorphismProperty.of_isPullback (P := @Surjective) (coverProduct_isPullback T W).flip inferInstance
  rw [← MorphismProperty.Over.w p]
  exact ⟨inferInstance,ht.comp (surjective_iff _ |>.mp ‹Surjective p.left›)⟩

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections AffineEtaleStalk ArtinSchreierTwist
set_option quotPrecheck false
variable {K : Type} [Field K] [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
variable (k : Type) [Field k] [Fintype k] [Algebra k K]
local notation "A" => Ring m d e
local notation "W" => equation m d e
local notation "layer" => EllipticHalving.tower (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
  (halfScalar_spec m d e) (normalizedElliptic m d e) 0
local notation "Y" => modTwoProductCover m d e k

/-- The geometric and arithmetic product covers have a common local
enumeration indexed by three torsion labels and q additive labels. -/
theorem modTwoProductCoverSheets :
    ∃ (T : (Spec (.of A)).Etale) (_ : IsFinite T.hom) (_ : Function.Surjective T.hom)
      (sheet : Fin 3 × Fin (Fintype.card k) → (T ⟶ Y)), enumeratesCoverSheets Y sheet := by
  have three : EllipticHalving.levelDegree 0 = 3 := by simp [EllipticHalving.levelDegree_eq]
  obtain ⟨T,finT,ht,a,ha⟩ := finiteEtaleBasisSheets (layer).etale ((layer).basis.some.reindex (finCongr three))
  obtain ⟨basis⟩ := (finiteEtale_fibre k A (parameter m d e)).2
  obtain ⟨U,finU,hu,b,hb⟩ := finiteEtaleBasisSheets (parameterCover_etale_over k m d e) basis
  obtain ⟨finite,onto⟩ := productSheetNeighbourhood T U ht hu
  exact ⟨T ⨯ U,finite,onto,_,productEnumeratesCoverSheets a b ha hb⟩

/-- Ordinary Shapiro on the indicated product, with arbitrary abelian
coefficients on its covering scheme and in every degree. -/
def modTwoProductOrdinaryShapiro (F : Sheaf (Y).left.smallEtaleTopology AddCommGrpCat.{0}) (n : ℕ) :
    Sheaf.H.{0} ((schemeCoverDirectImage Y).obj F) n ≃+ Sheaf.H.{0} F n := by
  apply Classical.choice
  obtain ⟨T,_,onto,sheet,enum⟩ := modTwoProductCoverSheets m d e k
  exact ⟨coverOrdinaryShapiro Y sheet onto enum F n⟩

/-- On the given product the permutation coefficients themselves, over
any commutative coefficient ring, compute ordinary constant cohomology upstairs. -/
def modTwoProductPermutationCohomology (R : Type) [CommRing R] (n : ℕ) :
    moduleCohomology (coverPermutationSheaf R Y) n ≃+
      Sheaf.H.{0} ((constantSheaf (Y).left.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of R)) n := by
  apply Classical.choice
  obtain ⟨T,_,onto,sheet,enum⟩ := modTwoProductCoverSheets m d e k
  exact ⟨permutationOrdinaryCohomology R Y onto sheet enum n⟩

end DimensionGrowth.FixedSquareEllipticOpen
