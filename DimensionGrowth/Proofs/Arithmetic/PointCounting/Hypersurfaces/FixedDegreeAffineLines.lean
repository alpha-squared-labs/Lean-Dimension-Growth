/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineSurfaceDirections
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.TernaryConic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

/-! Parallel lines on an affine surface with geometrically integral
leading form. No smoothness assumption on its section at infinity is
needed. The affine chart has last coordinate one. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- A nonlinear integral plane curve over an algebraically closed field
of characteristic zero has no nonzero translation direction on its cone. -/
theorem integralTernaryForm_noVertex {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {δ : ℕ} {G : Poly k 3} (hom : G.IsHomogeneous δ) (irr : Irreducible G) (degree : 2≤δ)
    {v : Vec k 3} (vertexDir : v∈vertex G) : v=0 := by
  by_contra nv
  let S := {x : Vec k 3 | eval x G=0}
  let V := k ∙ v
  obtain ⟨w,on,outside⟩ : ∃ w∈S, w∉V := by
    by_contra! all
    have contain : Submodule.span k S ≤ V := Submodule.span_le.mpr all
    rw [show Submodule.span k S=⊤ from irreducibleHypersurface_span hom irr degree] at contain
    have dim : finrank k V=1 := finrank_span_singleton nv
    rw [top_unique contain,finrank_top,finrank_fin_fun] at dim
    omega
  have ind : LinearIndependent k ![w,v] := linearIndependent_fin2.mpr
    ⟨nv,fun a ha ↦ outside (Submodule.mem_span_singleton.mpr ⟨a,ha⟩)⟩
  let W := Submodule.span k ({w,v} : Set _)
  have rank : finrank k W=2 := by
    have pair : Set.range ![w,v]=({w,v} : Set _) := by ext; simp [or_comm]
    change finrank k (Submodule.span k ({w,v} : Set _))=2
    rw [←pair]
    exact (finrank_span_eq_card ind).trans (Fintype.card_fin 2)
  obtain ⟨L,one,prime,dvd,_⟩ := hyperplaneFactor W rank G (by
    intro x hx
    obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [eval_add_vertex G vertexDir,hom.eval_smul,show eval w G=0 from on,mul_zero])
  have reverse := (prime.irreducible.associated_of_dvd irr dvd).symm.dvd
  have le := totalDegree_le_of_dvd_of_isDomain reverse prime.ne_zero
  rw [hom.totalDegree irr.ne_zero,one] at le
  omega

/-- A fixed nonvertex direction cuts a degree-δ surface by its
degree-(δ−1) polar. Every line through the direction is a component of
that proper intersection over the ground field. -/
theorem surfaceLines_through_nonvertex {k : Type} [Field k] [Infinite k] {δ : ℕ} {F : Poly k 4}
    (hom : F.IsHomogeneous δ) (irr : Irreducible F) (degree : 2≤δ)
    (v : Vec k 4) (nonvertex : polar F v≠0) :
    CardBound {U ∈ surfaceLines F | v∈U} (((δ-1)*δ:ℕ):ℝ) := by
  obtain ⟨r,rfl⟩ : ∃ r,δ=r+1 := ⟨δ-1,by omega⟩
  let I := Ideal.span {F}
  let Q := polar F v
  have dq : Q.IsHomogeneous r := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    exact (show (pderiv i F).IsHomogeneous r from hom.pderiv).C_mul _
  have proper : Q∉I := by
    intro h
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) nonvertex
    rw [hom.totalDegree irr.ne_zero,dq.totalDegree nonvertex] at le
    omega
  have deg := section_dimDegree (d:=1) I (projectiveIdeal_of_irreducibleForm hom irr degree)
    (hypersurface_dimDegree hom irr.ne_zero (by omega)) dq proper (by omega)
  obtain ⟨fin,count⟩ := linearComponents_count (I ⊔ Ideal.span {Q}) deg
  have sub : {U∈surfaceLines F | v∈U} ⊆ {U : Submodule k (Vec k 4) | finrank k U=2 ∧
      I ⊔ Ideal.span {Q} ≤ vanishingIdeal k (U : Set (Vec k 4))} := by
    rintro U ⟨⟨rank,van⟩,dir⟩
    exact ⟨rank,sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr van))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (polar_vanishes_on_subspace van dir)))⟩
  exact ⟨fin.subset sub,by exact_mod_cast (Set.ncard_le_ncard sub fin).trans count⟩

private def lastZeroEmbedding {k : Type} [Field k] : Vec k 3 →ₗ[k] Vec k 4 where
  toFun x := Fin.snoc x 0
  map_add' x y := by funext i; cases i using Fin.lastCases <;> simp only [Pi.add_apply,Fin.snoc_last,Fin.snoc_castSucc,add_zero]
  map_smul' a x := by funext i; cases i using Fin.lastCases <;> simp only [Pi.smul_apply,Fin.snoc_last,Fin.snoc_castSucc,smul_zero,RingHom.id_apply]

private theorem fixedDegree_noVertexAtInfinity {K : Type} [Field K] [CharZero K] {δ : ℕ}
    (F : Poly K 4) (boundary : geoForm δ (freezeTrailing (m:=3) (0 : Vec K 1) F)) (degree : 2≤δ)
    (p : Point K 3) : polar F (Fin.snoc p.rep 0)≠0 := by
  intro zero
  let G := freezeTrailing (m:=3) (0 : Vec K 1) F
  let J : Vec K 3 →ₗ[K] Vec K 4 := lastZeroEmbedding
  have eq : linearPullback J F=G := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback,show G=freezeTrailing (0 : Vec K 1) F from rfl,eval_freezeTrailing,Fin.append_right_eq_snoc]
    rfl
  have pg : polar G p.rep=0 := by
    rw [←eq,polar_linearPullback,show J p.rep=Fin.snoc p.rep 0 from rfl,zero,map_zero]
  let ι := algebraMap K (Alg K)
  have vGeometric : ι ∘ p.rep∈vertex (geometric G) := by
    change polar (geometric G) (ι ∘ p.rep)=0
    have mapped : geometric (polar G p.rep)=polar (geometric G) (ι ∘ p.rep) := by
      simp only [geometric,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,ι,Function.comp_def]
    rw [←mapped,pg]
    exact map_zero _
  have vz := integralTernaryForm_noVertex (boundary.1.map ι) boundary.2 degree vGeometric
  exact p.rep_ne_zero (funext fun i ↦ ι.injective ((congrFun vz i).trans ι.map_zero.symm))

/-- Over a fixed number field, the union of all contained affine
lines with two distinct points in the original box has O_{K,δ}(B)
points. The estimate includes singular geometrically integral curves
at infinity and requires no control of the lower coefficients. -/
theorem fixedDegreeAffineSurface_repeatedLines (K : Type) [Field K] [NumberField K]
    (δ : ℕ) (degree : 3≤δ) :
    ∃ C > (0:ℝ), ∀ F : Poly K 4, F.IsHomogeneous δ → Irreducible F →
      geoForm δ (freezeTrailing (m:=3) (0 : Vec K 1) F) → ∀ B ≥ (2:ℝ),
        CardBound (repeatedAffineLinePoints F B) (C*B) := by
  obtain ⟨h,hPos,curves⟩ := fixedDegreePlaneCurve_count K δ (by omega)
  obtain ⟨A,aPos,recips⟩ := sublinearHeight_reciprocal_sum (α := Point K 3) h hPos
  obtain ⟨c,cOne,lines⟩ := subspaceBox_height_count K 3
  let D := (2:ℝ)^finrank ℚ K
  let n : ℝ := ((δ-1)*δ:ℕ)
  have np : 0<n := by dsimp only [n]; exact_mod_cast Nat.mul_pos (by omega : 0<δ-1) (by omega : 0<δ)
  have cp := zero_lt_one.trans_le cOne
  let E := n*c*(D+1)
  have ep : 0<E := by dsimp only [E,D]; positivity
  refine ⟨E*A,mul_pos ep aPos,?_⟩
  intro F hom irr geo B big
  let G := freezeTrailing (m:=3) (0 : Vec K 1) F
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  let T := (atHeight_finite (hypersurface G) (D*B)).toFinset
  have sublinear (R : ℝ) (bigR : 2≤R) : CardBound {p∈hypersurface G | p.mulHeight≤R} (h*R^(3/4:ℝ)) := by
    apply (curves G geo R bigR).weaken
    apply mul_le_mul_of_nonneg_left _ hPos.le
    have three : (3:ℝ)≤δ := by exact_mod_cast degree
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have sum := recips Projectivization.mulHeight Projectivization.one_le_mulHeight (hypersurface G) sublinear T
    (fun p hp ↦ ((atHeight_finite _ _).mem_toFinset.mp hp).1)
  let I (p : Point K 3) := {U∈surfaceLines F | Fin.snoc p.rep (0:K) ∈ U}
  let X (U : Submodule K (Vec K 4)) := {x ∈ integralBox K 3 B | Fin.snoc x 1 ∈ U}
  let S (p : T) := {x | ∃ U∈I p.val, x∈X U}
  have each (p : T) : CardBound (S p) ((E*B)*p.val.mulHeight⁻¹) := by
    have bound := surfaceLines_through_nonvertex hom irr (by omega) (Fin.snoc p.val.rep 0)
      (fixedDegree_noVertexAtInfinity F geo (by omega) p.val)
    have addPos : 0≤c*(1+B/p.val.mulHeight) := by positivity
    have per (U : I p.val) : CardBound (X U.val) (c*(1+B/p.val.mulHeight)) := by
      rcases (X U.val).eq_empty_or_nonempty with empty | ⟨a,ha⟩
      · rw [empty]; exact ⟨Set.finite_empty,by simpa using addPos⟩
      have bnd := lines (K ∙ p.val.rep) 0 (finrank_span_singleton p.val.rep_ne_zero) a B bOne
      rw [planeHeight_pointSpan,Nat.zero_add,pow_zero,pow_one] at bnd
      exact bnd.subset fun x hx ↦ ⟨affineLine_in_direction _ U.property.1.1 _ U.property.2 ha.2 hx.2,hx.1⟩
    have allPts := cardBound_of_set_cover bound (S p) (fun U ↦ X U.val)
      (by rintro x ⟨U,hU,on⟩; exact ⟨⟨U,hU⟩,on⟩) addPos per
    apply allPts.weaken
    rw [←div_eq_mul_inv,le_div_iff₀ p.val.mulHeight_pos]
    have ht := ((atHeight_finite _ _).mem_toFinset.mp p.property).2
    change n*(c*(1+B/p.val.mulHeight))*p.val.mulHeight≤E*B
    calc
      _ = (n*c)*(p.val.mulHeight+B) := by field_simp
      _ ≤ (n*c)*(D*B+B) := mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) (mul_nonneg np.le cp.le)
      _ = _ := by dsimp only [E]; ring
  have sub : repeatedAffineLinePoints F B ⊆ ⋃ p : T,S p := by
    rintro x ⟨hx,U,line,ux,y,hy,uy,ne⟩
    let p := Projectivization.mk K (x-y) (sub_ne_zero.mpr ne)
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K (x-y) (sub_ne_zero.mpr ne)
    change (a:K) • (x-y)=p.rep at rep
    have dif : Fin.snoc (α:=fun _ ↦ K) x 1-Fin.snoc y 1=Fin.snoc (x-y) 0 := by
      funext i; cases i using Fin.lastCases <;> simp only [Pi.sub_apply,Fin.snoc_last,Fin.snoc_castSucc,sub_self]
    have multiple : (a:K) • Fin.snoc (α:=fun _ ↦ K) (x-y) 0=Fin.snoc p.rep 0 := by
      rw [←rep]; funext i; cases i using Fin.lastCases <;> simp only [Pi.smul_apply,Fin.snoc_last,Fin.snoc_castSucc,smul_zero]
    have dir : Fin.snoc p.rep (0:K) ∈ U := multiple ▸ U.smul_mem (a:K) (dif ▸ U.sub_mem ux uy)
    have vanish : eval p.rep G=0 := by
      rw [show G=freezeTrailing (0 : Vec K 1) F from rfl,eval_freezeTrailing,Fin.append_right_eq_snoc]
      exact line.2 _ dir
    have ht : p.mulHeight≤D*B := by rw [Projectivization.mulHeight_mk]; exact integralBox_difference_height bOne hx hy
    exact Set.mem_iUnion.mpr ⟨⟨p,(atHeight_finite _ _).mem_toFinset.mpr ⟨vanish,ht⟩⟩,U,⟨line,dir⟩,hx,ux⟩
  have fin := Set.finite_iUnion fun p ↦ (each p).1
  refine ⟨fin.subset sub,?_⟩
  calc
    _ ≤ ∑ p : T,((S p).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub fin).trans (Set.ncard_iUnion_le_of_fintype S)
    _ ≤ ∑ p : T,(E*B)*p.val.mulHeight⁻¹ := Finset.sum_le_sum fun p _ ↦ (each p).2
    _ = (E*B)*∑ p∈T,p.mulHeight⁻¹ := by rw [←Finset.mul_sum, Finset.sum_coe_sort T (fun p : Point K 3 ↦ p.mulHeight⁻¹)]
    _ ≤ (E*B)*A := mul_le_mul_of_nonneg_left sum (mul_nonneg ep.le bp.le)
    _ = _ := by ring

end DimensionGrowth
