/-
The affine-open computation of generic degree adapts Tau Ceti
Morphisms/Finite/Flat/Degree and Morphisms/Flat/Rank, revision 76161b5b,
copyright 2026 The Tau Ceti contributors, Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveUnramifiedSquareClasses
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Degree

/-! Restriction and norm on the function-field square classes occurring in
the Kummer description of the Picard two-torsion of a proper smooth curve. -/

@[expose] public noncomputable section
open scoped Classical
set_option quotPrecheck false
namespace DimensionGrowth.EtaleCompactSections.DivisorPowerClasses

variable (K L : Type*) [Field K] [Field L]
local notation "sq" F:arg => (nsmulAddMonoidHom (α := Additive (F)ˣ) 2).range

/-- The same quotient of the rational functions that contains the
unramified square classes in the geometric Picard calculation. -/
abbrev curveSquareClasses (F : Type*) [Field F] := Additive Fˣ ⧸ sq F

/-- A multiplicative map induces an additive map on the square classes. -/
def squareClassMap (f : K →* L) : curveSquareClasses K →+ curveSquareClasses L :=
  QuotientAddGroup.map (sq K) (sq L) (Units.map f).toAdditive (by
    rintro _ ⟨u,rfl⟩
    exact ⟨(Units.map f).toAdditive u,(map_nsmul (Units.map f).toAdditive 2 u).symm⟩)

private theorem double_class (x : curveSquareClasses K) : 2 • x = 0 := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (sq K) x
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨u,rfl⟩

private theorem odd_smul {d : ℕ} (odd : Odd d) (x : curveSquareClasses K) : d • x = x := by
  obtain ⟨n,rfl⟩ := odd
  rw [add_nsmul,two_mul,add_nsmul,← two_nsmul,double_class,one_nsmul]
  exact zero_add x

variable [Algebra K L] [FiniteDimensional K L]
local notation "res" => squareClassMap K L (algebraMap K L).toMonoidHom
local notation "norm" => squareClassMap L K (Algebra.norm K : L →* K)

/-- Restricting a square class to an extension of odd degree and then
taking its field norm recovers the class, including in positive characteristic. -/
theorem squareClassNorm_restriction (odd : Odd (Module.finrank K L)) (x : curveSquareClasses K) :
    norm (res x) = x := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (sq K) x
  let q := QuotientAddGroup.mk' (sq K)
  have eq : Units.map (Algebra.norm K : L →* K) ((Units.map (algebraMap K L).toMonoidHom) u.toMul) =
      u.toMul ^ Module.finrank K L := Units.ext (Algebra.norm_algebraMap (S := L) u.toMul.val)
  change q (Additive.ofMul (Units.map (Algebra.norm K : L →* K)
    (Units.map (algebraMap K L).toMonoidHom u.toMul))) = q u
  rw [eq]
  exact (map_nsmul q (Module.finrank K L) u).trans (odd_smul K odd _)

theorem squareClassRestriction_injective (odd : Odd (Module.finrank K L)) :
    Function.Injective (res) := Function.LeftInverse.injective (squareClassNorm_restriction K L odd)

variable [IsGalois K L]
local notation "act" a:arg => squareClassMap L L (a : L ≃ₐ[K] L).toAlgHom.toMonoidHom

/-- On square classes restriction of the field norm is the sum of all
Galois translates. -/
theorem squareClassRestriction_norm (x : curveSquareClasses L) :
    res (norm x) = ∑ a : L ≃ₐ[K] L, (act a) x := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (sq L) x
  let q := QuotientAddGroup.mk' (sq L)
  let v (a : L ≃ₐ[K] L) := Units.map a.toAlgHom.toMonoidHom u.toMul
  have eq : Units.map (algebraMap K L).toMonoidHom ((Units.map (Algebra.norm K : L →* K)) u.toMul) =
      ∏ a, v a := by
    apply Units.ext
    change algebraMap K L (Algebra.norm K u.toMul.val) = ((∏ a, v a : Lˣ) : L)
    rw [Units.coe_prod]
    exact Algebra.norm_eq_prod_automorphisms K u.toMul.val
  change q (Additive.ofMul (Units.map (algebraMap K L).toMonoidHom
    (Units.map (Algebra.norm K : L →* K) u.toMul))) = ∑ a, q (Additive.ofMul (v a))
  rw [eq,ofMul_prod,map_sum]

/-- Any square class fixed by the Galois group of an odd-degree extension
has a unique downstairs class. The field norm is that class. -/
theorem invariantSquareClass_descent (odd : Odd (Module.finrank K L)) (x : curveSquareClasses L)
    (fixed : ∀ a : L ≃ₐ[K] L, (act a) x = x) :
    res (norm x) = x ∧ ∀ y : curveSquareClasses K, res y = x → y = norm x := by
  have eq : res (norm x) = x := by
    rw [squareClassRestriction_norm]
    simp only [fixed,Finset.sum_const,Finset.card_univ]
    apply odd_smul
    simpa only [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank] using odd
  exact ⟨eq,fun y hy ↦ squareClassRestriction_injective K L odd (hy.trans eq.symm)⟩

end DimensionGrowth.EtaleCompactSections.DivisorPowerClasses

namespace DimensionGrowth.EtaleCompactSections
open AlgebraicGeometry CategoryTheory TopologicalSpace DivisorPowerClasses
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem cartierLocalOrder_dvd_map {R S K L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    (b : R →+* S) (g : K →+* L)
    (over : ∀ a, g (algebraMap R K a) = algebraMap S L (b a))
    (a : Additive Kˣ) (n : ℤ) (divides : n ∣ cartierLocalOrder R K a) :
    n ∣ cartierLocalOrder S L ((Units.map g.toMonoidHom).toAdditive a) := by
  let φ := (Units.map g.toMonoidHom).toAdditive
  obtain ⟨m,hm⟩ := divides
  obtain ⟨v,hv⟩ := cartierLocalOrder_surjective R K m
  have zero : cartierLocalOrder R K (a-n • v) = 0 := by rw [map_sub,map_zsmul,hv,hm,smul_eq_mul,sub_self]
  obtain ⟨u,hu⟩ := (cartierLocalOrder_unit_iff R K _).mp zero
  have lifted : cartierLocalOrder S L (φ (a - n • v)) = 0 := by
    apply (cartierLocalOrder_unit_iff S L _).mpr
    refine ⟨(Units.map b.toMonoidHom).toAdditive u,?_⟩
    rw [← hu]
    exact congrArg Additive.ofMul (Units.ext (over u.toMul.val).symm)
  rw [map_sub,map_zsmul,map_sub,map_zsmul,smul_eq_mul] at lifted
  exact ⟨cartierLocalOrder S L (φ v),sub_eq_zero.mp lifted⟩

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsFinite f] [IsDominant f]
  (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [IsProper p] [IsProper q]
  [SmoothOfRelativeDimension 1 p] [SmoothOfRelativeDimension 1 q]
  (dx : topologicalKrullDim X = 1) (dy : topologicalKrullDim Y = 1)

omit [IsAlgClosed k] [IsProper p] [IsProper q] in
include p q in
/-- Restricting a function-field square class along a finite map preserves
unramifiedness, including at ramified closed points of the proper curves. -/
theorem curveSquareClassRestriction_unramified (u : unramifiedPowerClasses dy 2) :
    squareClassMap Y.functionField X.functionField f.functionFieldMap.hom.toMonoidHom u.val ∈
      unramifiedPowerClasses dx 2 := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective
    (nsmulAddMonoidHom (α := Additive Y.functionFieldˣ) 2).range u.val
  let g := f.functionFieldMap.hom
  let φ := (Units.map g.toMonoidHom).toAdditive
  rw [← ha]
  apply (mem_unramifiedPowerClasses_iff dx 2 (φ a)).mpr
  have any := (mem_unramifiedPowerClasses_iff dy 2 a).mp (ha ▸ u.property)
  intro x
  let y : closedPoints Y := ⟨f x.val,by
    change IsClosed {f x.val}
    simpa only [Set.image_singleton] using f.isClosedMap _ x.property⟩
  let cx := curveClosedEquivCodimensionOne dx x
  let cy := curveClosedEquivCodimensionOne dy y
  have : IsDiscreteValuationRing (X.presheaf.stalk cx.val) := smoothCartier_closedPointDVR p x.val x.property
  have : IsDiscreteValuationRing (Y.presheaf.stalk cy.val) := smoothCartier_closedPointDVR q y.val y.property
  have : IsDiscreteValuationRing (X.presheaf.stalk x.val) := smoothCartier_closedPointDVR p x.val x.property
  have : IsDiscreteValuationRing (Y.presheaf.stalk y.val) := smoothCartier_closedPointDVR q y.val y.property
  have ox := ordinaryCurveOrder_eq_cartierLocalOrder X cx (φ a)
  have oy := ordinaryCurveOrder_eq_cartierLocalOrder Y cy a
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor] at ox oy
  change X.ord (φ a).toMul.val x.val = cartierLocalOrder (X.presheaf.stalk x.val) X.functionField (φ a) at ox
  change Y.ord a.toMul.val y.val = cartierLocalOrder (Y.presheaf.stalk y.val) Y.functionField a at oy
  rw [ox]
  exact cartierLocalOrder_dvd_map (f.stalkMap x.val).hom g (f.functionFieldMap_algebraMap_stalk x.val)
    a 2 (oy ▸ any y)

private theorem transportEmbedding {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (u : A ≃+ B) (v : C ≃+ D) (g : B →+ D) (inj : Function.Injective g) :
    ∃ i : A →+ C, Function.Injective i :=
  ⟨v.symm.toAddMonoidHom.comp (g.comp u.toAddMonoidHom),
    v.symm.injective.comp (inj.comp u.injective)⟩

include p q dx dy in
/-- On the actual étale Picard two-torsion, an odd extension degree makes
restriction of unramified function-field representatives injective. -/
theorem oddDegreePicardTwoTorsion_embedding :
    letI := f.functionFieldMap.hom.toAlgebra
    ∀ [FiniteDimensional Y.functionField X.functionField], Odd (Module.finrank Y.functionField X.functionField) →
    ∃ i : (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits Y) 1) 2).ker →+
      (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits X) 1) 2).ker, Function.Injective i := by
  let := f.functionFieldMap.hom.toAlgebra
  intro _ odd
  let g := squareClassMap Y.functionField X.functionField f.functionFieldMap.hom.toMonoidHom
  let h : unramifiedPowerClasses dy 2 →+ unramifiedPowerClasses dx 2 :=
    (g.comp (unramifiedPowerClasses dy 2).subtype).codRestrict (unramifiedPowerClasses dx 2)
      (curveSquareClassRestriction_unramified f p q dx dy)
  have injg : Function.Injective g := squareClassRestriction_injective Y.functionField X.functionField odd
  refine transportEmbedding (smoothProperPicardPowerClasses q dy 2 (by decide))
    (smoothProperPicardPowerClasses p dx 2 (by decide)) h ?_
  intro x y eq
  exact Subtype.ext (injg (show g x.val = g y.val from congrArg Subtype.val eq))

/-- The constant rank of a finite flat dominant map of integral schemes
is its generic function-field degree. -/
theorem finiteFlat_functionFieldRank {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] [IsDominant f] (y : Y) :
    letI := f.functionFieldMap.hom.toAlgebra
    f.finrank y = Module.finrank Y.functionField X.functionField := by
  let := f.functionFieldMap.hom.toAlgebra
  obtain ⟨U,hU,hy,-⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.Finite := by
    rw [← f.app_eq_appLE]; exact f.finite_app U hU
  have : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.Flat := f.flat_appLE hU hV le_rfl
  set φ := f.appLE U (f ⁻¹ᵁ U) le_rfl
  obtain ⟨a,rfl⟩ : y ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have pull : IsPullback (Spec.map φ) hV.fromSpec hU.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
      (by rw [hU.opensRange_fromSpec,hV.opensRange_fromSpec])
  calc
    _ = (Spec.map φ).finrank a := (Scheme.Hom.finrank_of_isPullback _ _ _ _ pull.flip a).symm
    _ = Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by
      rw [← f.finrank_appLE_eq_finrank_fieldRange_functionFieldMap hU]
      algebraize [φ.hom]
      have : a.asIdeal.IsPrime := a.isPrime
      exact (Scheme.Hom.finrank_SpecMap_algebraMap _ _ a).trans
        ((Module.rankAtStalk_eq a).trans (Ideal.finrank_fiber_eq_finrank a.asIdeal))
    _ = _ := (Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
      (RingEquiv.refl X.functionField) (by ext; rfl)).symm

include p q dx dy in
/-- At odd finite flat rank the actual étale Picard two-torsion on the
target injects into that on the source, also for maps ramified on the boundary. -/
theorem finiteFlatOdd_picardTwoTorsion_embedding [Flat f] (y : Y) (odd : Odd (f.finrank y)) :
    ∃ i : (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits Y) 1) 2).ker →+
      (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits X) 1) 2).ker, Function.Injective i := by
  let := f.functionFieldMap.hom.toAlgebra
  have fieldOdd : Odd (Module.finrank Y.functionField X.functionField) := finiteFlat_functionFieldRank f y ▸ odd
  have : FiniteDimensional Y.functionField X.functionField := .of_finrank_pos (by
    obtain ⟨m,hm⟩ := fieldOdd; omega)
  exact oddDegreePicardTwoTorsion_embedding f p q dx dy fieldOdd

include p q dx dy in
/-- Kummer theory transports the injection on unramified square classes
to an injection of ordinary binary first cohomology of the proper curves. -/
theorem finiteFlatOdd_binaryFirst_embedding [NeZero (2 : k)] [Flat f] (y : Y) (odd : Odd (f.finrank y)) :
    ∃ i : Sheaf.H.{0} (constantModTwoAbelian Y) 1 →+ Sheaf.H.{0} (constantModTwoAbelian X) 1,
      Function.Injective i := by
  obtain ⟨g,hg⟩ := finiteFlatOdd_picardTwoTorsion_embedding f p q dx dy y odd
  exact transportEmbedding (properModTwoFirstPicardTorsion Y q) (properModTwoFirstPicardTorsion X p) g hg

/-- A family of distinct dominant deck maps whose order equals the degree
enumerates all automorphisms of the function field of the cover. -/
theorem finiteFlat_deckGalois {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] [IsDominant f]
    (G : Type*) [Finite G] [Nonempty G] (t : G → (X ⟶ X)) [∀ a, IsDominant (t a)]
    (over : ∀ a, t a ≫ f = f) (faithful : Function.Injective t)
    (y : Y) (deg : f.finrank y = Nat.card G) :
    letI := f.functionFieldMap.hom.toAlgebra
    IsGalois Y.functionField X.functionField ∧
    ∃ e : G ≃ (X.functionField ≃ₐ[Y.functionField] X.functionField),
      ∀ a, (e a).toRingEquiv.toRingHom = (t a).functionFieldMap.hom := by
  let := f.functionFieldMap.hom.toAlgebra
  have rank := (finiteFlat_functionFieldRank f y).symm.trans deg
  have : FiniteDimensional Y.functionField X.functionField :=
    .of_finrank_pos (rank ▸ Nat.card_pos)
  let T (a : G) : X.functionField →ₐ[Y.functionField] X.functionField :=
    { (t a).functionFieldMap.hom with
      commutes' := fun u ↦ by
        have h := Scheme.Hom.functionFieldMap_comp (t a) f
        have congr_map {v w : X ⟶ Y} [IsDominant v] [IsDominant w] (eq : v = w) :
            v.functionFieldMap = w.functionFieldMap := by subst w; rfl
        exact congrArg (fun s : Y.functionField ⟶ X.functionField ↦ s.hom u)
          (h.symm.trans (congr_map (over a))) }
  have inj : Function.Injective T := by
    intro a b eq
    let : X.Over Y := ⟨f⟩
    have : IsSeparated (X ↘ Y) := inferInstanceAs (IsSeparated f)
    have : (t a).IsOver Y := ⟨over a⟩
    have : (t b).IsOver Y := ⟨over b⟩
    apply faithful
    apply Scheme.Hom.ext_of_functionFieldMap_eq Y
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom eq)
  have count : Nat.card (X.functionField →ₐ[Y.functionField] X.functionField) = Nat.card G :=
    le_antisymm ((card_algHom_le_finrank Y.functionField X.functionField X.functionField).trans_eq rank)
      (Nat.card_le_card_of_injective T inj)
  let e := (Equiv.ofBijective T ((Nat.bijective_iff_injective_and_card T).mpr ⟨inj,count.symm⟩)).trans
    (algEquivEquivAlgHom Y.functionField X.functionField).toEquiv.symm
  refine ⟨IsGalois.of_card_aut_eq_finrank _ _ ((Nat.card_congr e.symm).trans rank.symm),e,?_⟩
  intro a
  exact congrArg AlgHom.toRingHom ((algEquivEquivAlgHom Y.functionField X.functionField).apply_symm_apply (T a))

end DimensionGrowth.EtaleCompactSections
