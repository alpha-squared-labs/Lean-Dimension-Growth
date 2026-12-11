/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricComponents
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.ZeroDimensional
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! The arithmetic descent step reduces to a bound for the total degree
of the intersection of the two selected geometric components. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- A reduced projective cover, with every nonempty projective component
charged at its own dimension. The cone vertex alone needs no entry. -/
@[expose] def projectiveDegreeCover {k : Type*} [Field k] {n : ℕ} (J : Ideal (Poly k n)) (M : ℕ) : Prop :=
  ∃ pieces : List (Ideal (Poly k n) × ℕ × ℕ), (pieces.map (fun p ↦ p.2.2)).sum ≤ M ∧
    (∀ t ∈ pieces, J ≤ t.1 ∧ IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2) ∧
    ∀ x : Vec k n, x ≠ 0 → (x ∈ zeroLocus k J ↔ ∃ t ∈ pieces, x ∈ zeroLocus k t.1)

theorem properSection_degreeCover {k : Type*} [Field k] {n d δ r : ℕ}
    (I : Ideal (Poly k n)) (hI : IsProjectiveIdeal I) (degree : DimDegree I d δ)
    {F : Poly k n} (hf : F.IsHomogeneous r) (hn : F ∉ I) (hr : 0 < r) :
    projectiveDegreeCover (I ⊔ Ideal.span {F}) (r*δ) := by
  obtain ⟨l,b,p,c⟩ := properSection_components I hI degree hf hn hr
  refine ⟨l,b,?_,c⟩
  intro t ht
  obtain ⟨h,u,_,pos,v⟩ := p t ht
  exact ⟨h.le,u,pos,v⟩

private theorem zeroLocus_sup_eq_inter {k : Type*} [Field k] {n : ℕ} (P Q : Ideal (Poly k n)) :
    zeroLocus k (P ⊔ Q) = zeroLocus k P ∩ zeroLocus k Q := by
  ext x
  constructor
  · intro h
    exact ⟨zeroLocus_anti_mono (show P ≤ P ⊔ Q from le_sup_left) h,
      zeroLocus_anti_mono (show Q ≤ P ⊔ Q from le_sup_right) h⟩
  · rintro ⟨hp,hq⟩ g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hg
    rw [map_add,hp _ ha,hq _ hb,add_zero]

/-- With a constant uniform in δ the only input left to DESC is a total-degree cover of
the intersection of the selected geometric minimal primes. -/
theorem conjugateIntersection_uniformOfDegreeCover (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ), ∀ (δ : ℕ) (I : Ideal (Poly K n)) (d : ℕ), IsProjectiveIdeal I → DimDegree I d δ →
      (let J := I.map (map (algebraMap K (Alg K)))
       ∀ P ∈ J.minimalPrimes, ∀ Q ∈ J.minimalPrimes, P ≠ Q → projectiveDegreeCover (P ⊔ Q) (δ^2)) →
      conjugateIntersectionAt I d δ (C*(δ:ℝ)^2) := by
  obtain ⟨C,one,bound⟩ := geometricCover_uniformHeightBound K n
  refine ⟨C,one,fun δ I d hI degree meet ↦ ⟨fun eq hδ ↦ zeroDimensional_noPoint I hI.2.1 (eq ▸ degree) hδ,?_⟩⟩
  intro hn
  let : I.IsPrime := hI.2.1
  let E := Alg K
  obtain ⟨P,hP,Q,hQ,ne⟩ := distinct_geometric_minimalPrimes I hn
  obtain ⟨l,total,prop,cov⟩ := meet P hP Q hQ ne
  obtain ⟨distinct,topP,topQ,rational,dim⟩ := geometricPair_projective_geometry I hI degree hP hQ ne
  have cover := cov
  rw [zeroLocus_sup_eq_inter] at cover
  have dimP := coneDimension_of_dimDegree I hI degree
  have hnvar : d ≤ n := by
    have ambient := ringKrullDim_quotient_le I
    rw [dimP, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add,Nat.card_fin] at ambient
    have : d+1 ≤ n := by exact_mod_cast ambient
    omega
  have dimPiece (t) (ht : t ∈ l) : t.2.1+1 ≤ d := by
    obtain ⟨le,prime,_,deg⟩ := prop t ht
    have sub := zeroLocus_anti_mono (K := E) le
    rw [zeroLocus_sup_eq_inter] at sub
    let : t.1.IsPrime := prime.2.1
    have vd : affineDim (zeroLocus E t.1) = ↑(t.2.1+1) := by
      rw [affineDim, IsPrime.vanishingIdeal_zeroLocus,coneDimension_of_dimDegree _ prime deg]
    have incl := vanishingIdeal_anti_mono (k := E) sub
    have cmp := ringKrullDim_le_of_surjective (Ideal.Quotient.factor incl) (Ideal.Quotient.factor_surjective incl)
    change affineDim (zeroLocus E t.1) ≤ affineDim (zeroLocus E P ∩ zeroLocus E Q) at cmp
    rw [vd] at cmp
    rcases dim with empty | ⟨e,he,hd⟩
    · have ep := Set.eq_empty_of_subset_empty (empty ▸ sub)
      exact (prime.2.1.ne_top (by rw [← IsPrime.vanishingIdeal_zeroLocus (K := E) t.1,ep,vanishingIdeal_empty])).elim
    · rw [he] at cmp
      have h1 : t.2.1+1 ≤ e := by exact_mod_cast cmp
      exact h1.trans (by exact_mod_cast hd)
  have points (p : Point K n) (hp : p∈idealPoints I) : ∃ t∈l, extendVec (algebraMap K E) p.rep∈zeroLocus E t.1 := by
    have nz : extendVec (algebraMap K E) p.rep ≠ 0 := fun h ↦ p.rep_ne_zero
      (funext fun i ↦ (algebraMap K E).injective ((congrFun h i).trans (map_zero _).symm))
    exact (cover _ nz).mp (rational _ hp)
  refine ⟨fun B hB ↦ ?_,_,_,distinct,topP,topQ,rational,dim,?_⟩
  · simpa only [Nat.cast_pow] using bound (δ^2) E (idealPoints I) d hnvar l total (fun t ht ↦
      ⟨(prop t ht).2.1,(prop t ht).2.2.2,(prop t ht).2.2.1,dimPiece t ht⟩) points B (by linarith)
  · let entry (t : Ideal (Poly E n) × ℕ × ℕ) := (zeroLocus E t.1,t.2)
    refine ⟨l.map entry,by simpa [entry,List.map_map,Function.comp_def] using total,?_,?_⟩
    · intro p hp
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
      obtain ⟨_,prime,_,deg⟩ := prop t ht
      let : t.1.IsPrime := prime.2.1
      have eq := IsPrime.vanishingIdeal_zeroLocus (K := E) t.1
      exact ⟨⟨congrArg (zeroLocus E) eq,fun a _ h ↦ homogeneous_zeroLocus_smul _ prime.1 h a⟩,
        eq.symm ▸ prime.2.1,show DimDegree _ _ _ from eq.symm ▸ deg⟩
    · intro z nz
      rw [cover z nz]
      constructor
      · rintro ⟨t,ht,h⟩; exact ⟨entry t,List.mem_map.mpr ⟨t,ht,rfl⟩,h⟩
      · rintro ⟨u,hu,h⟩
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        exact ⟨t,ht,h⟩

/-- For fixed K,n,δ the only input left to DESC is a total-degree cover of
the intersection of the selected geometric minimal primes. -/
theorem conjugateIntersection_of_degreeCover (K : Type) [Field K] [NumberField K] (n δ : ℕ) :
    ∃ C : ℝ, ∀ (I : Ideal (Poly K n)) (d : ℕ), IsProjectiveIdeal I → DimDegree I d δ →
      (let J := I.map (map (algebraMap K (Alg K)))
       ∀ P ∈ J.minimalPrimes, ∀ Q ∈ J.minimalPrimes, P ≠ Q → projectiveDegreeCover (P ⊔ Q) (δ^2)) →
      conjugateIntersectionAt I d δ C := by
  obtain ⟨C,_,all⟩ := conjugateIntersection_uniformOfDegreeCover K n
  exact ⟨_,all δ⟩

/-- The generator of a homogeneous principal ideal over a field is
homogeneous. Each nonzero component of the generator is divisible by it. -/
theorem homogeneous_principal_generator {k : Type*} [Field k] {n : ℕ} {G : Poly k n}
    (h : ∀ f ∈ Ideal.span {G}, ∀ t : ℕ, homogeneousComponent t f ∈ Ideal.span {G}) :
    G.IsHomogeneous G.totalDegree := by
  intro m hm
  change (Finsupp.weight (fun _ : Fin n ↦ 1)) m = _
  rw [← Finsupp.degree_eq_weight_one]
  have mem := h G (Ideal.mem_span_singleton_self G) m.degree
  have nz : homogeneousComponent m.degree G ≠ 0 := fun he ↦ hm (by
    simpa [coeff_homogeneousComponent] using congrArg (fun p : Poly k n ↦ p.coeff m) he)
  have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nz
  rw [(homogeneousComponent_isHomogeneous m.degree G).totalDegree nz] at le
  exact (le_totalDegree (mem_support_iff.mpr hm)).antisymm le

/-- For an integral hypersurface this gives all of DESC, including the
degree-squared cover and the uniform number-field count. -/
theorem hypersurface_conjugateIntersection (K : Type) [Field K] [NumberField K] (n δ : ℕ) :
    ∃ C : ℝ, ∀ (F : Poly K n) (d : ℕ), F ≠ 0 → F.IsHomogeneous δ →
      IsProjectiveIdeal (Ideal.span {F}) → DimDegree (Ideal.span {F}) d δ →
      conjugateIntersectionAt (Ideal.span {F}) d δ C := by
  obtain ⟨C,desc⟩ := conjugateIntersection_of_degreeCover K n δ
  refine ⟨C,fun F d nf hf hi deg ↦ desc _ d hi deg ?_⟩
  dsimp only
  intro P hP Q hQ ne
  let E := Alg K
  let G := geometric F
  have ng : G ≠ 0 := (map_ne_zero_iff _ (map_injective (algebraMap K E) (algebraMap K E).injective)).mpr nf
  have ext : (Ideal.span {F}).map (map (algebraMap K E)) = Ideal.span {G} := by
    rw [Ideal.map_span,Set.image_singleton]; rfl
  obtain ⟨hp,e,eb,_,ed⟩ := geometricComponent_degree _ hi deg P hP
  obtain ⟨hq,_⟩ := geometricComponent_degree _ hi deg Q hQ
  have inc : ¬ Q ≤ P := fun le ↦ ne ((hP.2 hQ.1 le).antisymm le)
  have min : Q ∈ (Ideal.span {G}).minimalPrimes := ext ▸ hQ
  let : Q.IsPrime := min.isPrime
  have nb : Q ≠ ⊥ := fun hz ↦ ng (Ideal.mem_bot.mp (hz ▸ min.le (Ideal.mem_span_singleton_self _)))
  have ht : Q.height = 1 := (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q min).antisymm
    (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp nb))
  obtain ⟨g,eq⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one ht
  change Q = Ideal.span {g} at eq
  have gn : g ≠ 0 := fun hz ↦ nb (by simpa [hz] using eq)
  have gr : 0 < g.totalDegree := Nat.pos_of_ne_zero fun hz ↦ hq.2.1.ne_top (eq.trans
    (Ideal.span_singleton_eq_top.mpr (by
      have he := totalDegree_eq_zero_iff_eq_C.mp hz
      have nc : g.coeff 0 ≠ 0 := fun h ↦ gn (by rw [he,h,map_zero])
      exact he ▸ nc.isUnit.map MvPolynomial.C)))
  have mem : G ∈ Ideal.span {g} := by rw [← eq]; exact min.le (Ideal.mem_span_singleton_self G)
  have size := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) ng
  rw [show G.totalDegree = δ from (hf.map (algebraMap K E)).totalDegree ng] at size
  have out : g ∉ P := fun h ↦ inc (eq.trans_le ((Ideal.span_singleton_le_iff_mem P).mpr h))
  rw [eq] at hq ⊢
  obtain ⟨l,b,u,v⟩ := properSection_degreeCover P hp ed (homogeneous_principal_generator hq.1) out gr
  exact ⟨l,b.trans (by simpa [pow_two] using Nat.mul_le_mul size eb),u,v⟩

end DimensionGrowth
