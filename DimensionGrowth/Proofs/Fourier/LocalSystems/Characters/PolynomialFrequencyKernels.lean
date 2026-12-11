/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantIncidenceCoordinates
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! A polynomially parametrized family of full-row-rank frequency tests.
The possible exceptional frequencies lie in the image of a constructible
family of linear kernels. The dimension bound includes the parameters. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

/-- The first map describes the base frequency. The matrix acts on the
remaining frequencies. All polynomials have integer coefficients. -/
structure PolynomialFrequencyFamily (t m n r : ℕ) where
  base : Fin m → Poly ℤ t
  matrix : Matrix (Fin r) (Fin n) (Poly ℤ t)

namespace PolynomialFrequencyFamily
variable {t m n r : ℕ} (D : PolynomialFrequencyFamily t m n r) {k : Type} [Field k]

def integerEval (y : Vec k t) : Poly ℤ t →+* k := (eval y).comp (map (Int.castRingHom k))

def baseAt (y : Vec k t) : Vec k m := integerEval y ∘ D.base

def matrixAt (y : Vec k t) : Matrix (Fin r) (Fin n) k := D.matrix.map (integerEval y)

def source (k : Type) [Field k] : Set (Vec k (t+n)) :=
  {z | r≤(D.matrixAt (front z)).rank ∧ D.matrixAt (front z) *ᵥ back z=0}

def support (k : Type) [Field k] : Set (Vec k (m+n)) :=
  {z | ∃ y : Vec k t, r≤(D.matrixAt y).rank ∧ D.matrixAt y *ᵥ back z=0 ∧ D.baseAt y=front z}

private theorem degree_map (p : Poly ℤ t) : (map (Int.castRingHom k) p).totalDegree≤p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private theorem source_complexity : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k],complexity (D.source k) b := by
  let d := Finset.univ.sup (fun i ↦ Finset.univ.sup (fun j ↦ (D.matrix i j).totalDegree))
  obtain ⟨b,low⟩ := polynomialMatrix_rankLt_complexity t r n r d
  obtain ⟨c,high⟩ := constructibleComplement_bound t b
  let a := (t+n)+(max r (d+1))+1
  refine ⟨((t+n)+c)+a+((t+n)+c)*a,?_⟩
  intro k _ _
  let M := D.matrix.map (map (Int.castRingHom k))
  have degrees (i j) : (M i j).totalDegree≤d := (degree_map (D.matrix i j)).trans
    ((Finset.le_sup (f:=fun j ↦ (D.matrix i j).totalDegree) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i ↦ Finset.univ.sup (fun j ↦ (D.matrix i j).totalDegree)) (Finset.mem_univ i)))
  let H := LinearMap.funLeft k k (Fin.castAdd n : Fin t → Fin (t+n))
  have openSet := complexity_linearPullback H (high k _ (low k M degrees))
  let E (i : Fin r) : Poly k (t+n) := ∑ j,rename (Fin.castAdd n) (M i j)*X (j.natAdd t)
  let A : Chart k (t+n) := ⟨List.ofFn E,[]⟩
  have bounded : A.bounded (max r (d+1)) := by
    refine ⟨by simp [A],?_⟩
    simp only [A,List.append_nil,List.forall_mem_ofFn_iff]
    intro i
    apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul (rename (Fin.castAdd n) (M i j)) (X (j.natAdd t))).trans
    rw [totalDegree_X]
    exact (Nat.add_le_add_right ((totalDegree_rename_le ..).trans (degrees i j)) 1).trans (le_max_right ..)
  convert openSet.inter (Chart.complexity_carrier bounded) using 1
  ext z
  have value (i) : eval z (E i)=(D.matrixAt (front z) *ᵥ back z) i := by
    simp [E,M,matrixAt,integerEval,Matrix.mulVec,dotProduct,eval_rename,front,back,Function.comp_def];rfl
  have matric : M.map (eval (H z))=D.matrixAt (front z) := rfl
  change (r≤_ ∧ _=0) ↔ (¬(M.map (eval (H z))).rank<r) ∧ z∈A.carrier
  simp only [matric,not_lt,A,Chart.carrier,List.forall_mem_ofFn_iff,List.not_mem_nil,IsEmpty.forall_iff,and_true,value,funext_iff,Pi.zero_apply,Set.mem_ofPred_eq,implies_true]

private theorem source_dimension [IsAlgClosed k] {b : ℕ} (cx : complexity (D.source k) b) :
    dimAtMost (D.source k) ((t+(n-r) : ℕ) : ℤ) := by
  apply incidence_dimension_over_head _ cx (Set.univ : Set (Vec k t)) (dimAtMost_of_affineDim_le _ (affineDim_univ t).le)
    (fun _ _ ↦ Set.mem_univ _)
  intro y
  let A := D.matrixAt y
  have mem (w : Vec k n) : Fin.append y w∈D.source k ↔ r≤A.rank ∧ A *ᵥ w=0 := by
    change (r≤(D.matrixAt (front (Fin.append y w))).rank ∧ _=0) ↔ _
    rw [show front (Fin.append y w)=y from funext (Fin.append_left y w),show back (Fin.append y w)=w from funext (Fin.append_right y w)]
  by_cases h : r≤A.rank
  · apply dimAtMost_subset (T:=(A.mulVecLin.ker : Set (Vec k n))) (fun w hw ↦ ((mem w).mp hw).2)
    apply dimAtMost_of_affineDim_le
    rw [subspace_affineDim]
    have eq := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at eq
    exact_mod_cast (show finrank k A.mulVecLin.ker≤n-r by omega)
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ h ((mem w).mp hw).1)

/-- One complexity budget works over every algebraically closed field.
A base chart with t parameters and r independent tests on n twisting
frequencies has image dimension at most t+n-r. -/
theorem support_bounds : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k],
    complexity (D.support k) b ∧ affineDim (D.support k)≤(t+(n-r) : ℕ) := by
  obtain ⟨c,src⟩ := D.source_complexity
  let d := max 1 (Finset.univ.sup fun i ↦ (D.base i).totalDegree)
  obtain ⟨b,image⟩ := parametrizedImage_complexity (t+n) 0 (m+n) c d
  refine ⟨b,fun k _ _ ↦ ?_⟩
  let P : Fin (m+n) → Poly k ((t+n)+0) := Fin.append
    (fun i ↦ rename (fun j : Fin t ↦ (j.castAdd n).castAdd 0) (map (Int.castRingHom k) (D.base i)))
    (fun j : Fin n ↦ X ((j.natAdd t).castAdd 0))
  have value (z : Vec k (t+n)) (v : Vec k 0) : (fun i ↦ eval (Fin.append z v) (P i))=Fin.append (D.baseAt (front z)) (back z) := by
    funext i;cases i using Fin.addCases with
    | left j =>
      simp only [P,Fin.append_left,eval_rename,baseAt,integerEval,Function.comp_apply,RingHom.comp_apply]
      rw [show Fin.append z v ∘ (fun j : Fin t ↦ (j.castAdd n).castAdd 0)=front z from funext fun h ↦ Fin.append_left z v _]
    | right j => simp only [P,Fin.append_right,eval_X,Fin.append_left];rfl
  have eq : D.support k=parametrizedImage (D.source k) P := by
    ext z
    constructor
    · rintro ⟨y,rank,zero,base⟩
      let u := Fin.append y (back (m:=m) z)
      have hd : front u=y := funext (Fin.append_left _ _)
      have tl : back u=back (m:=m) z := funext (Fin.append_right _ _)
      exact ⟨u,show r≤(D.matrixAt (front u)).rank ∧ _=0 from by rw [hd,tl];exact ⟨rank,zero⟩,
        Fin.elim0,by rw [value,hd,tl,base];exact Fin.append_castAdd_natAdd⟩
    · rintro ⟨u,⟨rank,zero⟩,v,rfl⟩;rw [value]
      exact ⟨front u,rank,by rwa [show back (Fin.append (D.baseAt (front u)) (back u))=back u from funext (Fin.append_right _ _)],
        (funext (Fin.append_left _ _)).symm⟩
  rw [eq]
  refine ⟨image k _ P (src k) (fun i ↦ ?_),?_⟩
  · cases i using Fin.addCases with
    | left j => simp only [P,Fin.append_left];exact (totalDegree_rename_le ..).trans ((degree_map _).trans
        ((Finset.le_sup (f:=fun j ↦ (D.base j).totalDegree) (Finset.mem_univ j)).trans (le_max_right ..)))
    | right j => simp only [P,Fin.append_right,totalDegree_X];exact le_max_left ..
  · have ds := affineDim_le_of_dimAtMost (d:=t+(n-r)) (D.source_dimension (src k))
    exact (parametrizedImage_dimension _ _).trans (by simpa only [Nat.cast_zero,add_zero] using ds)

/-- A kernel point over the ground field belongs to this same geometric
support after extension of scalars. -/
theorem support_mem (y : Vec k t) (w : Vec k n) (L : Vec k n →ₗ[k] Vec k r)
    (mat : D.matrixAt y=L.toMatrix') (onto : Function.Surjective L) (zero : L w=0) :
    geomGrid (D.support (Alg k)) (Fin.append (D.baseAt y) w) := by
  let φ := algebraMap k (Alg k)
  let u := extendVec φ y
  have evals (p : Poly ℤ t) : integerEval u p=φ (integerEval y p) := by
    change eval u (map (Int.castRingHom (Alg k)) p)=φ (eval y (map (Int.castRingHom k) p))
    rw [MvPolynomial.map_eval, MvPolynomial.map_map]
    have hom : φ.comp (Int.castRingHom k)=Int.castRingHom (Alg k) := Subsingleton.elim ..
    rw [hom];rfl
  have geom : D.matrixAt u=L.toMatrix'.map φ := by rw [←mat];exact Matrix.ext fun i j ↦ evals _
  have front' : front (extendVec φ (Fin.append (D.baseAt y) w))=extendVec φ (D.baseAt y) := funext fun i ↦ congrArg φ (Fin.append_left ..)
  have back' : back (extendVec φ (Fin.append (D.baseAt y) w))=extendVec φ w := funext fun i ↦ congrArg φ (Fin.append_right ..)
  refine ⟨u,?_,?_,?_⟩
  · rw [geom,←finrank_range_mulVecLin,LinearMap.range_eq_top.mpr (geometricQuotient_surjective L onto),finrank_top,finrank_fin_fun]
  · rw [back',geom];change (L.toMatrix'.map φ).mulVecLin _=_
    rw [geometricQuotient_extendVec L w,zero];exact funext fun i ↦ φ.map_zero
  · rw [front'];exact funext fun i ↦ evals _

end PolynomialFrequencyFamily
/-- Coordinate formulas for a family, natural in the coefficient ring.
Evaluating them on the generic integral variables gives its polynomials. -/
structure FrequencyFormula (t m n r : ℕ) where
  base {R : Type} [CommRing R] : Vec R t → Vec R m
  tests {R : Type} [CommRing R] : Vec R t → Vec R n → Vec R r
  base_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Vec R t) :
    f ∘ base x=base (f ∘ x)
  tests_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Vec R t) (w : Vec R n) :
    f ∘ tests x w=tests (f ∘ x) (f ∘ w)

namespace FrequencyFormula
variable {t m n r : ℕ} (T : FrequencyFormula t m n r)

def family : PolynomialFrequencyFamily t m n r :=
  ⟨T.base X, Matrix.of fun i j ↦ T.tests X (Pi.single j 1) i⟩

def ordinary : FrequencyFormula t m n 0 where
  base := T.base
  tests := fun _ _ ↦ Fin.elim0
  base_map := T.base_map
  tests_map := fun _ _ _ ↦ funext (fun i ↦ i.elim0)

/-- Once the displayed tests agree with a surjection in the ground
field, its actual zero frequencies belong to the geometric support. -/
theorem mem {k : Type} [Field k] (y : Vec k t) (w : Vec k n) (L : Vec k n →ₗ[k] Vec k r)
    (tests : ∀ v,T.tests y v=L v) (onto : Function.Surjective L) (zero : L w=0) :
    geomGrid (T.family.support (Alg k)) (Fin.append (T.base y) w) := by
  let f := PolynomialFrequencyFamily.integerEval y
  have vars : f ∘ (X : Fin t → Poly ℤ t)=y := funext fun i ↦ by simp [f,PolynomialFrequencyFamily.integerEval]
  have base : T.family.baseAt y=T.base y := (T.base_map f X).trans (congrArg _ vars)
  rw [←base]
  apply T.family.support_mem y w L _ onto zero
  ext i j
  have single : f ∘ Pi.single j (1 : Poly ℤ t)=Pi.single j 1 := by funext h;simp [Pi.single_apply,apply_ite]
  exact (congrFun (T.tests_map f X (Pi.single j 1)) i).trans (by rw [vars,single,tests];rfl)

theorem ordinary_mem {k : Type} [Field k] (y : Vec k t) (w : Vec k n) :
    geomGrid (T.ordinary.family.support (Alg k)) (Fin.append (T.base y) w) :=
  T.ordinary.mem y w 0 (fun _ ↦ funext (fun i ↦ i.elim0)) (fun v ↦ ⟨0,funext (fun i ↦ i.elim0)⟩) rfl

end FrequencyFormula
end DimensionGrowth
