/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseCubicAxis
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionRank
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! The second flag of the short-section counts in dimensions five through seven. Project each
cubic–polar intersection away from a single exterior point of the prescribed plane. There are at
most three projections, one for each line component of its cubic. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

omit [CharZero k] in
/-- A linear factor of the extended cubic cuts out a line in the
original plane. Every direction on that line has a vanishing polar
at the same translate of the extension vector. -/
theorem reducibleExtension_polarLine (F : Poly k n) (hom : F.IsHomogeneous 3)
    (T : Vec k 3 →ₗ[k] Vec k n) (u : Vec k 3) (out : eval (T u) F ≠ 0) (w : Vec k n)
    (red : ¬Irreducible (linearPullback (extendTernaryFrame T w) F)) :
    ∃ (V : Submodule k (Vec k 3)) (t : k), finrank k V = 2 ∧
      (∀ v ∈ V, eval v (linearPullback T F) = 0) ∧ eval (t • T u+w) F = 0 ∧
      ∀ v ∈ V, eval (t • T u+w) (polar F (T v)) = 0 := by
  let J := extendTernaryFrame T w
  let G := linearPullback J F
  let E := cubicInfinity k
  have image (v) : J (E v) = T v := extendTernaryFrame_infinity T w v
  have exterior : eval (E u) G ≠ 0 := by rwa [show G = _ from rfl,eval_linearPullback,image]
  have ng : G ≠ 0 := fun z ↦ exterior (z ▸ map_zero _)
  obtain ⟨L,Q,linear,_,_,factor⟩ := linearQuadricProduct (homogeneous_linearPullback J hom) ng red
  obtain ⟨a,rfl⟩ := homogeneous_one linear
  let l := dotProductEquiv k (Fin 4) a
  let μ := l.comp E
  have evaluates (v : Vec k 4) : eval v (linForm a) = l v := by simp [linForm,l,dotProduct]
  have van (p) (hp : p ∈ l.ker) : eval p G = 0 := by
    change eval p (linearPullback J F) = 0
    rw [factor,map_mul,evaluates,LinearMap.mem_ker.mp hp,zero_mul]
  have unit : μ u ≠ 0 := fun z ↦ exterior (van _ z)
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero (show μ ≠ 0 from fun z ↦ unit (z ▸ rfl))
  rw [finrank_fin_fun] at dim
  let e : Vec k 4 := Fin.cons 1 0
  let t := -(l e)/μ u
  let p := e + t • E u
  have hp : p ∈ l.ker := by
    change l (e+t • E u) = 0
    rw [map_add,map_smul,show l (E u) = μ u from rfl,smul_eq_mul]
    dsimp only [t]; field_simp; ring
  have val : J p = t • T u+w := by
    rw [show p = _ from rfl,map_add,map_smul,image]
    simp [J,e,extendTernaryFrame_apply,Fin.tail_cons,add_comm]
  refine ⟨μ.ker,t,by omega,?_,?_,?_⟩
  · intro v h
    rw [eval_linearPullback,← image,← eval_linearPullback]
    exact van (E v) h
  · exact val ▸ (eval_linearPullback J p F).symm.trans (van p hp)
  · intro v h
    have pol := polar_vanishes_on_subspace van (show E v ∈ l.ker from h) p hp
    change eval p (polar (linearPullback J F) (E v)) = 0 at pol
    rwa [polar_linearPullback,eval_linearPullback,image,val] at pol

/-- A nonzero restriction to the plane and a vertex intersection of
vector rank at most one give a coefficient-uniform open of integral
extensions, even when the cubic on the plane has repeated factors. -/
theorem planeExtension_certificate (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F → ∀ T : Vec k 3 →ₗ[k] Vec k n,
      linearPullback T F ≠ 0 →
      finrank k ((LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))).comap T) ≤ 1 →
      ∃ P : Poly k n, P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ w, eval w P ≠ 0 →
        Irreducible (linearPullback (extendTernaryFrame T w) F) := by
  classical
  obtain ⟨d,project⟩ := cubicPolar_projectionCertificate n hn
  refine ⟨3*d,?_⟩
  intro k _ _ _ F hom irr T proper vertex
  let G := linearPullback T F
  obtain ⟨u,out⟩ : ∃ u, eval u G ≠ 0 := by
    by_contra! zero
    exact proper (MvPolynomial.funext fun v ↦ (zero v).trans (map_zero _).symm)
  have off : eval (T u) F ≠ 0 := (eval_linearPullback T u F) ▸ out
  let S := {V : Submodule k (Vec k 3) | finrank k V = 2 ∧ ∀ v ∈ V, eval v G = 0}
  obtain ⟨fin,size⟩ := containedHyperplanes_count (d := 1) (homogeneous_linearPullback T hom) proper (by decide)
  let _ := (show S.Finite from fin).fintype
  have card : Fintype.card S ≤ 3 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact size
  have active (V : S) : ∃ v ∈ V.val, polar F (T v) ≠ 0 := by
    by_contra! all
    have sub : V.val ≤ (LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))).comap T :=
      fun v hv ↦ (show polar F (T v) = 0 from all v hv)
    have dim := (Submodule.finrank_mono sub).trans vertex
    rw [V.property.1] at dim; omega
  choose v mem active using active
  choose P nz degree test using fun V : S ↦ project k F hom irr (T (v V)) (T u) (active V)
  refine ⟨∏ V, P V,Finset.prod_ne_zero_iff.mpr (fun V _ ↦ nz V),?_,?_⟩
  · exact (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum fun V _ ↦ degree V).trans
      (by simpa using Nat.mul_le_mul_right d card))
  intro w hit
  by_contra red
  obtain ⟨V,t,rk,on,root,all⟩ := reducibleExtension_polarLine F hom T u off w red
  let h : S := ⟨V,rk,on⟩
  have nonzero : eval w (P h) ≠ 0 := fun z ↦ hit ((map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ h) z))
  exact test h w nonzero t root (all _ (mem h))

/-- On a proper marked plane, the polar of the smooth point and the
polar of any exterior point are independent. In particular the plane
meets the original vector vertex in rank at most one. -/
theorem markedPlane_vertexRank {F : Poly k n} (hom : F.IsHomogeneous 3)
    (T : Vec k 3 →ₗ[k] Vec k n) (x : Vec k 3) (on : eval (T x) F = 0)
    (smooth : gradientAt F (T x) ≠ 0) (proper : linearPullback T F ≠ 0) :
    finrank k ((LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))).comap T) ≤ 1 := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  let M := D.comp T
  change finrank k M.ker ≤ 1
  obtain ⟨u,out⟩ : ∃ u, eval (T u) F ≠ 0 := by
    by_contra! all
    exact proper (MvPolynomial.funext fun v ↦ (eval_linearPullback T v F).trans ((all v).trans (map_zero _).symm))
  have nx : M x ≠ 0 := by
    intro zero
    have triple := (cubicTriplePoint_iff_vertex hom (T x)).mpr zero
    exact smooth (funext ((pointOrder_two_iff_singular F (T x)).mp
      (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) triple)).2)
  let a : M.range := ⟨M x,LinearMap.mem_range_self M x⟩
  let b : M.range := ⟨M u,LinearMap.mem_range_self M u⟩
  have ind : LinearIndependent k ![a,b] := by
    apply (LinearIndependent.pair_iff' (show a ≠ 0 from fun h ↦ nx (congrArg Subtype.val h))).mpr
    intro c eq
    have direction : T u-c • T x ∈ vertex F := by
      change D (T u-c • T x) = 0
      rw [map_sub,map_smul,sub_eq_zero]
      exact (congrArg Subtype.val eq).symm
    have van := eval_add_vertex F direction (c • T x) 1
    exact out (by simpa only [one_smul,add_sub_cancel,hom.eval_smul,on,mul_zero] using van)
  have low := ind.fintype_card_le_finrank
  have ranks := M.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at ranks
  rw [Fintype.card_fin] at low
  omega

/-- Over an algebraically closed field one integer column, from a grid
independent of the marked plane and cubic, gives a full-rank extension. -/
theorem markedPlane_gridExtension (n : ℕ) (hn : 4 ≤ n) :
    ∃ d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F → ∀ T : Vec k 3 →ₗ[k] Vec k n,
      Function.Injective T → linearPullback T F ≠ 0 → ∀ x, eval (T x) F = 0 → gradientAt F (T x) ≠ 0 →
      ∃ a : Fin n → Fin (d+1), let w (i) := ((a i).val:k)
        w ∉ LinearMap.range T ∧ Irreducible (linearPullback (extendTernaryFrame T w) F) := by
  obtain ⟨D,cert⟩ := planeExtension_certificate n (by omega)
  refine ⟨D+1,?_⟩
  intro k _ _ _ F hom irr T inj proper x hx smooth
  obtain ⟨P,np,degree,test⟩ := cert k F hom irr T proper (markedPlane_vertexRank hom T x hx smooth proper)
  have sub : LinearMap.range T ≠ ⊤ := by
    have dim := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
    rintro eq; rw [eq,finrank_top,finrank_fin_fun] at dim; omega
  obtain ⟨l,nl,van⟩ := (LinearMap.range T).exists_dual_map_eq_bot_of_lt_top sub.lt_top inferInstance
  let a := (dotProductEquiv k (Fin n)).symm l
  let L := linForm a
  have value (v) : eval v L = l v := by
    rw [← (dotProductEquiv k (Fin n)).apply_symm_apply l]
    change eval v (linForm a) = ∑ i, a i * v i
    simp [linForm]
  have nz : L ≠ 0 := by
    intro z; apply nl; apply LinearMap.ext; intro v
    change l v = 0
    rw [← value,z,map_zero]
  have dL : L.totalDegree ≤ 1 := totalDegree_finsetSum_le (fun _ _ ↦ (totalDegree_mul ..).trans (by simp))
  obtain ⟨b,hit⟩ := boundedPolynomialValue (P*L) (mul_ne_zero np nz)
    ((totalDegree_mul ..).trans (Nat.add_le_add degree dL))
  rw [map_mul,value] at hit
  exact ⟨b,fun mem ↦ right_ne_zero_of_mul hit ((Submodule.map_le_iff_le_comap.mp van.le) mem),
    test _ (left_ne_zero_of_mul hit)⟩

private theorem extendTernary_matrix {K E : Type} [Field K] [Field E] (ι : K →+* E)
    (T : Vec K 3 →ₗ[K] Vec K n) (w : Vec K n) :
    ((extendTernaryFrame T w).toMatrix'.map ι).mulVecLin =
      extendTernaryFrame (T.toMatrix'.map ι).mulVecLin (ι ∘ w) := by
  apply LinearMap.toMatrix'.injective
  rw [Matrix.toMatrix'_mulVecLin]
  ext i j
  cases j using Fin.cases with
  | zero =>
    have tail {R : Type} [Field R] : Fin.tail (Pi.single (0 : Fin 4) 1 : Vec R 4) = 0 := by
      funext l; simp [Fin.tail]
    simp [Matrix.map_apply,LinearMap.toMatrix'_apply,extendTernaryFrame_apply,tail]
  | succ j =>
    have tail {R : Type} [Field R] : Fin.tail (Pi.single j.succ 1 : Vec R 4) = Pi.single j 1 := by
      funext l; simp [Fin.tail,Pi.single_apply]
    simp [Matrix.map_apply,LinearMap.toMatrix'_apply,extendTernaryFrame_apply,tail]

/-- In the given ground-field coordinates a bounded integer vector
extends the prescribed plane through a smooth point to a geometrically
integral cubic surface. No smoothness of the cubic *on the plane* is required. -/
theorem rationalMarkedPlane_gridExtension (n : ℕ) (hn : 4 ≤ n) :
    ∃ d : ℕ, ∀ (K : Type) [Field K] [CharZero K] (F : Poly K n),
      geoForm 3 F → ∀ T : Vec K 3 →ₗ[K] Vec K n, Function.Injective T →
      linearPullback T F ≠ 0 → ∀ x, eval (T x) F = 0 → gradientAt F (T x) ≠ 0 →
      ∃ a : Fin n → Fin (d+1), let w (i) := ((a i).val:K)
        Function.Injective (extendTernaryFrame T w) ∧ geoForm 3 (linearPullback (extendTernaryFrame T w) F) := by
  obtain ⟨d,chooseCol⟩ := markedPlane_gridExtension n hn
  refine ⟨d,?_⟩
  intro K _ _ F geo T inj proper x hx smooth
  let ι := algebraMap K (Alg K)
  let T' := (T.toMatrix'.map ι).mulVecLin
  have image (z : Vec K 3) : T' (ι ∘ z) = ι ∘ T z := by
    funext i
    change (∑ j, ι (T.toMatrix' i j)*ι (z j)) = ι (T z i)
    rw [← T.toMatrix'_mulVec z]; simp [Matrix.mulVec,dotProduct]
  have inj' : Function.Injective T' := by
    apply Matrix.mulVec_injective_iff.mpr
    apply (linearIndependent_algebraMap_comp_iff (S := Alg K) (v := T.toMatrix'.col)).mpr
    apply Matrix.mulVec_injective_iff.mp
    exact fun _ _ h ↦ inj (by simpa using h)
  have proper' : linearPullback T' (geometric F) ≠ 0 := by
    change linearPullback (T.toMatrix'.map ι).mulVecLin (MvPolynomial.map ι F) ≠ 0
    rw [← linearPullback_baseChange]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr proper
  have on : eval (T' (ι ∘ x)) (geometric F) = 0 := by
    rw [image]; exact (MvPolynomial.map_eval ι (T x) F).symm.trans (hx ▸ map_zero ι)
  have regular : gradientAt (geometric F) (T' (ι ∘ x)) ≠ 0 := by
    rw [image]
    intro hz; apply smooth; funext j; apply ι.injective
    change ι (eval (T x) (pderiv j F)) = ι 0
    rw [MvPolynomial.map_eval,map_zero]
    simpa only [gradientAt,geometric,pderiv_map,Pi.zero_apply,ι] using congrFun hz j
  obtain ⟨a,out,irr⟩ := chooseCol (Alg K) (geometric F) (geo.1.map ι) geo.2 T' inj' proper' _ on regular
  let w (i : Fin n) := ((a i).val:K)
  have coords : ι ∘ w = fun i ↦ ((a i).val:Alg K) := funext fun i ↦ map_natCast ι _
  refine ⟨a,extendTernaryFrame_injective inj ?_,homogeneous_linearPullback _ geo.1,?_⟩
  · rintro ⟨z,hz⟩
    exact out ⟨ι ∘ z,(image z).trans ((congrArg (ι ∘ ·) hz).trans coords)⟩
  · change Irreducible (MvPolynomial.map ι (linearPullback (extendTernaryFrame T w) F))
    rw [linearPullback_baseChange,extendTernary_matrix,coords]
    exact irr

end DimensionGrowth
