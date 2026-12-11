/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisIntersections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Detection

/-! From finite Galois Čech exactness to the actual small étale cohomology of
the unit sheaf. Each cohomology class dies on a finite Galois cover. Strong
induction, simultaneously over the finite extension fields, kills lower
cohomology of the finite intersections needed for Čech detection. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}

variable (K : Type) [Field K]
local notation "S" => Spec (.of K)
local notation "J" => (S).smallEtaleTopology

/-- The Čech complex of the singleton finite Galois covering family with unit coefficients. -/
abbrev galoisUnitCech (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :=
  (cechComplexFunctor (fun _ : Unit ↦ galoisObject K L)).obj (etaleUnits S).obj

/-- Any positive cohomology class at the terminal object of the étale site of a
field restricts to zero on some finite Galois subextension of its separable closure. -/
theorem exists_galois_killing_cohomology (F : Sheaf (J) Ab) (n : ℕ)
    (x : F.H'.{0} (n+1) (baseObject S)) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      (F.cohomologyPresheaf (n+1)).map (toBase (galoisObject K L)).op x = 0 := by
  let D := Presheaf.equalizerSieve x (0 : (F.cohomologyPresheaf (n+1)).obj (op (baseObject S)))
  have cov : D ∈ (J) (baseObject S) := (injectiveResolution F).cohomologyPresheaf_equalizerSieve_zero_mem n x
  obtain ⟨U,f,u,hf,_⟩ := (covering_iff _).mp cov (default : S)
  obtain ⟨L,⟨g⟩⟩ := exists_galois_neighbourhood K U u
  have h := D.downward_closed hf g
  rw [eq_toBase (g ≫ f)] at h
  exact ⟨L,h.trans (map_zero _)⟩

private theorem galoisCoversTop (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    (J).CoversTop (fun _ : Unit ↦ galoisObject K L) := by
  let T := baseObject S
  let term : IsTerminal T := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ g ↦ eq_toBase g)
  let U := fun _ : Unit ↦ galoisObject K L
  let f := fun i ↦ toBase (U i)
  apply ((J).coversTop_iff_of_isTerminal T term U).mpr
  rw [← Sieve.ofArrows_eq_ofObjects term U f]
  apply (covering_iff _).mpr
  intro x
  exact ⟨U (), f (), (default : Spec (.of L)), Sieve.ofArrows_mk _ _ (),
    Subsingleton.elim (α:=S) _ _⟩

/-- If the lower positive cohomology groups over finite extensions are already known,
Čech exactness is required only in the subsequent degrees through n+1. -/
theorem etaleUnits_positive_of_galoisCechFrom (seed n : ℕ)
    (initial : ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
      (q : ℕ), q < seed → Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of E))) (q+1)))
    (exact : ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
      (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
      (q : ℕ), seed ≤ q → q ≤ n → (galoisUnitCech E L).ExactAt (q+1)) :
    Subsingleton (Sheaf.H.{0} (etaleUnits S) (n+1)) := by
  have all (q : ℕ) : q ≤ n → ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E],
      Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of E))) (q+1)) := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro bound E field alg fin
      by_cases start : q < seed
      · exact initial E q start
      let T := baseObject (Spec (.of E))
      let term : IsTerminal T := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ g ↦ eq_toBase g)
      let F := etaleUnits (Spec (.of E))
      have lower (j : ℕ) (lt : j < q) (M : Type) [Field M] (v : Spec (.of M) ⟶ Spec (.of E)) [Etale v] :
          Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of M))) (j+1)) := by
        obtain ⟨φ,rfl⟩ := Spec.map_surjective v
        let : Algebra E M := φ.hom.toAlgebra
        have : Algebra.FiniteType E M := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mp
          (inferInstance : LocallyOfFiniteType (Spec.map φ))
        have : FiniteDimensional E M := finite_of_finite_type_of_isJacobsonRing E M
        let : Algebra K M := (φ.hom.comp (algebraMap K E)).toAlgebra
        have : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq' rfl
        have : FiniteDimensional K M := Module.Finite.trans E M
        exact ih j lt (lt.le.trans bound) M
      have van : Subsingleton (F.H'.{0} (q+1) T) := by
        apply subsingleton_of_forall_eq 0
        intro x
        obtain ⟨L,hx⟩ := exists_galois_killing_cohomology E F q x
        let U := fun _ : Unit ↦ galoisObject E L
        apply cohomologyPresheaf_eq_zero_of_cechExactAt U term (galoisCoversTop E L) q
        · intro m a j lt
          let V := fun i ↦ U (a i)
          have : CompactSpace (∏ᶜ V).left := compact_etale_finProduct _ V
            (fun _ ↦ inferInstanceAs (CompactSpace (Spec (.of L))))
          exact compactEtaleUnits_zero_of_fields (∏ᶜ V) (j+1) (lower j lt)
        · exact exact E L q (Nat.le_of_not_gt start) bound
        · intro i
          rw [eq_toBase (term.from (U i))]
          exact hx
      exact ⟨fun a b ↦ (F.cohomologyPresheafObjIsoH (q+1) term).symm.addCommGroupIsoToAddEquiv.injective (van.elim _ _)⟩
  exact all n le_rfl K

/-- In particular, exactness in all positive degrees up to the target suffices. -/
theorem etaleUnits_positive_of_galoisCech (n : ℕ)
    (exact : ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
      (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
      (q : ℕ), q ≤ n → (galoisUnitCech E L).ExactAt (q+1)) :
    Subsingleton (Sheaf.H.{0} (etaleUnits S) (n+1)) :=
  etaleUnits_positive_of_galoisCechFrom K 0 n (fun _ _ _ _ _ h ↦ (Nat.not_lt_zero _ h).elim)
    (fun E _ _ _ L _ _ _ _ q _ bound ↦ exact E L q bound)

/-- For a geometric function field, Hilbert 90 and Tsen fill the first two
degrees. Degree three requires just degree-three Galois Čech exactness, and
degree four requires only degrees three and four. -/
theorem functionField_units_positive_of_galoisCech (k : Type) [Field k] [IsAlgClosed k]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (n : ℕ)
    (exact : ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
      (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
      (q : ℕ), 2 ≤ q → q ≤ n → (galoisUnitCech E L).ExactAt (q+1)) :
    Subsingleton (Sheaf.H.{0} (etaleUnits S) (n+1)) := by
  apply etaleUnits_positive_of_galoisCechFrom K 2 n _ exact
  intro E field alg finite q lt
  have rank : q = 0 ∨ q = 1 := by omega
  rcases rank with rfl | rfl
  · exact etaleUnits_H1_subsingleton E
  · let : Algebra (RatFunc k) E := ((algebraMap K E).comp (algebraMap (RatFunc k) K)).toAlgebra
    have : IsScalarTower (RatFunc k) K E := IsScalarTower.of_algebraMap_eq' rfl
    have := Module.Finite.trans (R:=RatFunc k) K E
    exact etaleUnits_H2_subsingleton k E

end DimensionGrowth.EtaleField
