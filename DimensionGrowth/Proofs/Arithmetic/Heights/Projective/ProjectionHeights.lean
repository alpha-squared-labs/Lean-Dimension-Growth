/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionFibres

/-! Transfer from a bounded finite projection on the geometric cones to
the original number-field points and their relative heights. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem intMap_extend {K E : Type*} [Field K] [Field E] (ι : K →+* E) {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (x : Vec K n) :
    extendVec ι (intMap A x) = intMap A (extendVec ι x) := by
  funext i; simp [extendVec,intMap]

theorem intMap_scale {k : Type*} [Field k] {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (x : Vec k n) (a : k) :
    intMap A (a • x) = a • intMap A x := by
  funext i
  simp only [intMap,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm .. |>.symm

private theorem intMap_fibre {K : Type*} [Field K] {n m d δ : ℕ}
    (I : Ideal (Poly K n)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I) (degree : DimDegree I d δ)
    (A : Matrix (Fin m) (Fin n) ℤ) {y : Vec (Alg K) m} (ny : y ≠ 0)
    (finite : (zeroLocus (Alg K) I ∩ (intMap A ⁻¹' {y})).Finite) :
    let E := Alg K
    let J := I.map (MvPolynomial.map (algebraMap K E))
    let fibre := zeroLocus E J ∩ (intMap A ⁻¹' {y})
    fibre.Finite ∧ fibre.ncard ≤ δ := by
  let E := Alg K
  let ι := algebraMap K E
  let J := I.map (MvPolynomial.map ι)
  let : J.IsPrime := geom
  have min : J ∈ J.minimalPrimes := by simp [Ideal.minimalPrimes_eq_subsingleton_self]
  obtain ⟨hp,a,le,pos,dp⟩ := geometricComponent_degree I hi degree J min
  have sub : zeroLocus E J ⊆ zeroLocus E I := by
    intro x hx g hg
    have val : eval x (MvPolynomial.map ι g) = 0 := hx _ (Ideal.mem_map_of_mem _ hg)
    simpa only [eval_map,aeval_def] using val
  have fin := finite.subset (Set.inter_subset_inter_left _ sub)
  let L (i : Fin m) : Poly E n := linForm (fun j ↦ (A i j:E))
  have linear i : (L i).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin n) E 1).sum_mem fun j _ ↦ (isHomogeneous_X E j).C_mul _
  have on (x : Vec E n) (i) : eval x (L i) = intMap A x i := by simp [L,linForm,intMap]
  have eq : {x ∈ zeroLocus E J | ∀ i, eval x (L i) = y i} = zeroLocus E J ∩ (intMap A ⁻¹' {y}) := by
    ext x; simp only [on,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,funext_iff]
  exact ⟨fin,(eq ▸ finiteLinearFibre_card J hp dp pos L linear y ny (eq.symm ▸ fin)).trans le⟩

/-- Once the bounded projection in the bounded birational projection has been constructed, its height
estimate holds simultaneously for every height and all matrices in the
given coefficient box. It suffices that all nonzero geometric fibres are finite. -/
theorem projectionHeight_count (K : Type) [Field K] [NumberField K] (N h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m d δ : ℕ) (I : Ideal (Poly K (N+1)))
      (A : Matrix (Fin m) (Fin (N+1)) ℤ) (G : Poly K m),
      IsProjectiveIdeal I → primeGeometric I → DimDegree I d δ → (∀ i j, (A i j).natAbs ≤ h) →
      projectionGeometry I A G → ∀ B : ℝ, (atHeight (idealPoints I) B).ncard ≤
        δ * (atHeight (hypersurface G) (c*B)).ncard := by
  classical
  obtain ⟨c,hc,height⟩ := intMap_height_bound K (N+1) h
  refine ⟨c,hc,?_⟩
  intro m d δ I A G hi geom degree entries hG B
  obtain ⟨centre,imageEq,fibres,_⟩ := hG
  let E := Alg K
  let ι := algebraMap K E
  let J := I.map (MvPolynomial.map ι)
  let : J.IsPrime := geom
  let : I.IsPrime := hi.2.1
  have min : J ∈ J.minimalPrimes := by simp [Ideal.minimalPrimes_eq_subsingleton_self]
  have liftPoint {x : Vec K (N+1)} (hx : x ∈ zeroLocus K I) :
      extendVec ι x ∈ zeroLocus E J := rationalPoint_mem_geometricComponent I J min hx
  have origPoint {x : Vec K (N+1)} (hx : x ∈ zeroLocus K I) :
      extendVec ι x ∈ zeroLocus E I := by
    intro g hg
    have eq := (liftPoint hx) _ (Ideal.mem_map_of_mem _ hg)
    change eval _ (MvPolynomial.map ι g) = 0 at eq
    simpa only [eval_map,aeval_def] using eq
  have lift_ne {l : ℕ} {x : Vec K l} (hx : x ≠ 0) : extendVec ι x ≠ 0 :=
    fun hz ↦ hx (funext fun i ↦ ι.injective ((congrFun hz i).trans ι.map_zero.symm))
  let D := atHeight (idealPoints I) B
  let Y := atHeight (hypersurface G) (c*B)
  have dFin : D.Finite := atHeight_finite _ _
  have yFin : Y.Finite := atHeight_finite _ _
  have nonzero (p : D) : intMap A p.val.rep ≠ 0 := by
    intro hz
    apply lift_ne p.val.rep_ne_zero (centre _ (origPoint p.property.1) ?_)
    rw [← intMap_extend,hz]; exact funext fun _ ↦ map_zero ι
  let proj (p : D) := Projectivization.mk K (intMap A p.val.rep) (nonzero p)
  choose u scale using fun p : D ↦ Projectivization.exists_smul_eq_mk_rep K
    (intMap A p.val.rep) (nonzero p)
  let v (p : D) : Vec K (N+1) := (u p : K) • p.val.rep
  have im (p : D) : intMap A (v p) = (proj p).rep := (intMap_scale A _ _).trans (scale p)
  have lies (p : D) : v p ∈ zeroLocus K I := homogeneous_zeroLocus_smul I hi.1 p.property.1 _
  have recover (p : D) : Projectivization.mk K (v p) (smul_ne_zero (u p).ne_zero p.val.rep_ne_zero) = p.val :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨(u p:K),rfl⟩).trans p.val.mk_rep
  have out (p : D) : proj p ∈ Y := by
    refine ⟨?_,?_⟩
    · have mem : intMap A (extendVec ι (v p)) ∈ intMap A '' zeroLocus E I := ⟨_,origPoint (lies p),rfl⟩
      rw [imageEq,← intMap_extend,im] at mem
      change eval (ι ∘ (proj p).rep) (MvPolynomial.map ι G) = 0 at mem
      apply ι.injective
      rwa [map_eval,map_zero]
    · have height_rep : Height.mulHeight p.val.rep = p.val.mulHeight := by
        simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.val.mk_rep
      change (Projectivization.mk K _ _).mulHeight ≤ _
      rw [Projectivization.mulHeight_mk]
      exact (height m A entries _).trans (mul_le_mul_of_nonneg_left (height_rep.trans_le p.property.2) hc.le)
  let f (p : D) : Y := ⟨proj p,out p⟩
  have fibreBound (y : Y) : Nat.card {p : D // f p = y} ≤ δ := by
    let z := extendVec ι y.val.rep
    let S := zeroLocus E J ∩ (intMap A ⁻¹' {z})
    obtain ⟨fin,card⟩ := intMap_fibre I hi geom degree A (lift_ne y.val.rep_ne_zero) (fibres z)
    let : Finite S := fin.to_subtype
    let g (p : {p : D // f p = y}) : S := ⟨extendVec ι (v p.val),liftPoint (lies p.val),by
      change intMap A _ = z
      rw [← intMap_extend,im,show proj p.val = y.val from congrArg Subtype.val p.property]⟩
    apply (Nat.card_le_card_of_injective g ?_).trans card
    intro p r he
    have hv : v p.val = v r.val := funext fun i ↦ ι.injective (congrFun (congrArg Subtype.val he) i)
    apply Subtype.ext
    apply Subtype.ext
    rw [← recover p.val,← recover r.val]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1,by rw [one_smul,hv]⟩
  let := yFin.fintype
  let := dFin.fintype
  change D.ncard ≤ δ * Y.ncard
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  exact (Finset.sum_le_sum (fun y _ ↦ fibreBound y)).trans_eq (by simp [Nat.card_eq_fintype_card,mul_comm])

/-- The remaining existence assertion in the bounded birational projection, with all constants in the
original order. The height and fibre-count conclusion follows over every
number field from this geometry. -/
theorem finiteProjection_of_geometry
    (geometry : ∀ N δ : ℕ, 2 ≤ δ → ∃ h : ℕ, ∀ (K : Type) [Field K] [NumberField K]
      (I : Ideal (Poly K (N+1))) (d : ℕ), IsProjectiveIdeal I → primeGeometric I → DimDegree I d δ →
      ∃ (A : Matrix (Fin (d+2)) (Fin (N+1)) ℤ) (G : Poly K (d+2)),
        (∀ i j, (A i j).natAbs ≤ h) ∧ geoForm δ G ∧ projectionGeometry I A G) :
    Claim.finiteProjection := by
  intro N δ hδ
  obtain ⟨h,existsA⟩ := geometry N δ hδ
  refine ⟨h,?_⟩
  intro K _ _
  obtain ⟨c,hc,count⟩ := projectionHeight_count K N h
  refine ⟨c,hc,?_⟩
  intro I d hi hg degree
  obtain ⟨A,G,entries,form,geom⟩ := existsA K I d hi hg degree
  exact ⟨A,G,entries,form,geom,fun B _ ↦ count _ d δ I A G hi hg degree entries geom B⟩

end DimensionGrowth
