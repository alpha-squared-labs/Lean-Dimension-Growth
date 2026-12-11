/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeConormalRank
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.EssentialFiniteness

/-! The Jacobian of equations of an irreducible set has rank at most
its codimension at every point. Over a perfect field of positive
characteristic the separating basis need not consist of the original
coordinates. Differentiating rational functions in those coordinates
supplies the requisite number of independent differentials. -/

public noncomputable section
open KaehlerDifferential Module Matrix MvPolynomial
open scoped nonZeroDivisors
namespace DimensionGrowth

theorem jacobian_rank_on_primeSet {k : Type} [Field k] [PerfectField k] {m n d : ℕ}
    (S : Set (Vec k n)) (prime : (vanishingIdeal k S).IsPrime) (dim : affineDim S=d)
    (P : Fin m → Poly k n) (van : ∀ i, P i∈vanishingIdeal k S) (y : Vec k n) (hy : y∈S) :
    (jacobian P y).rank+d≤n := by
  classical
  let I := vanishingIdeal k S
  let A := Poly k n ⧸ I
  let : I.IsPrime := prime
  let : IsDomain A := inferInstanceAs (IsDomain (Poly k n ⧸ I))
  let L := FractionRing A
  let φ := (IsScalarTower.toAlgHom k A L).comp (Ideal.Quotient.mkₐ k I)
  let x (i : Fin n) := φ (X i)
  have evaluation : aeval x=φ := by ext i; simp [x]
  have zero (f : Poly k n) : φ f=0 ↔ f∈I := by
    change algebraMap A L (Ideal.Quotient.mk I f)=0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A L),Ideal.Quotient.eq_zero_iff_mem]
  let T := Fintype.linearCombination L (fun i ↦ D k L (x i))
  have poly (p : Poly k n) : D k L (φ p)∈T.range := by
    rw [←evaluation,differential_aeval_coordinates]
    exact ⟨fun i ↦ aeval x (pderiv i p),rfl⟩
  have inRange (v : L) : D k L v∈T.range := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A v
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Derivation.leibniz_div]
    exact T.range.smul_mem _ (T.range.sub_mem (T.range.smul_mem _ (poly p)) (T.range.smul_mem _ (poly q)))
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors A)
  have : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k A L
  obtain ⟨s,basis,sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → L))) L := by
    have eq : Set.range ((↑) : s → L) = (s : Set L) :=
      Set.ext fun _ ↦ ⟨fun ⟨i,h⟩ ↦ h ▸ i.property,fun h ↦ ⟨⟨_,h⟩,rfl⟩⟩
    rwa [eq]
  have ind := separatingBasis_differentials basis
  have sub : Submodule.span L (Set.range (fun i : s ↦ D k L i.val)) ≤ T.range :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inRange i.val)
  have lower := Submodule.finrank_mono sub
  rw [finrank_span_eq_card ind,Fintype.card_coe] at lower
  obtain ⟨u,a,actual,free⟩ := independent_projective_coordinates I
  have independent : AlgebraicIndependent k (x ∘ a) :=
    free.map' (f:=IsScalarTower.toAlgHom k A L) (IsFractionRing.injective A L)
  have usize : u≤s.card := by
    have h := independent.cardinalMk_le_trdeg.trans_eq basis.cardinalMk_eq_trdeg.symm
    simpa using h
  have deq : d=u := by exact_mod_cast dim.symm.trans actual
  let M : Matrix (Fin m) (Fin n) (Poly k n) := .of fun i j ↦ pderiv j (P i)
  let G := M.map φ.toRingHom
  have rel : Submodule.span L (Set.range G.row)≤T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (∑ j, φ (pderiv j (P i)) • D k L (x j))=0
    rw [←evaluation,←differential_aeval_coordinates,evaluation,(zero _).mpr (van i),map_zero]
  have rank := Submodule.finrank_mono rel
  rw [G.finrank_span_range_row] at rank
  have specialize : (jacobian P y).rank≤G.rank :=
    matrix_rank_specialization M φ.toRingHom (eval y) (fun f h ↦ (zero f).mp h y hy)
  have total := T.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at total
  omega

end DimensionGrowth
