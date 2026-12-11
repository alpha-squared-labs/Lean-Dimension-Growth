/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! The five largest weights can give a maximal linear singular component
on the original twelve-dimensional vector space. The argument works with
the geometric Hessian and the original three-dimensional vertex. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- In a nine-dimensional cubic, if every product of two of the last
five directions and an arbitrary third direction is forbidden, their
span is an actual five-dimensional space of singular points. -/
theorem nineWeighted_singularFiveSpace {k : Type} [Field k] [CharZero k] {G : Poly k 9}
    (hom : G.IsHomogeneous 3) {w : Vec ℝ 9} (weights : normalWeights G w)
    (heavy : 1 < w (Tuple.sort w 0) + 2*w (Tuple.sort w 4)) :
    ∃ D : Submodule k (Vec k 9), finrank k D=5 ∧ (D : Set _) ⊆ singularCone G := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  let top (i : Fin 5) := σ (Fin.natAdd 4 i)
  let b := Pi.basisFun k (Fin 9)
  let D := Submodule.span k (Set.range (b ∘ top))
  have dim : finrank k D=5 := (finrank_span_eq_card
    (b.linearIndependent.comp top (σ.injective.comp (Fin.natAdd_injective 5 4)))).trans (Fintype.card_fin _)
  have sorted : Monotone u := Tuple.monotone_sort w
  have high (i : Fin 5) : u 4 ≤ w (top i) := sorted
    (show (4:Fin 9) ≤ Fin.natAdd 4 i by change 4 ≤ 4+i.val; omega)
  have supported (x : Vec k 9) (hx : x∈D) : supportedAtWeight w (u 4) x := by
    intro j nz
    by_contra! lt
    let f : Vec k 9 →ₗ[k] k := LinearMap.proj j
    have incl : D ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change b (top i) j=0
      simpa only [b,Pi.basisFun_apply] using (Pi.single_eq_of_ne
        (M:=fun _ : Fin 9 ↦ k) (show j≠top i from fun e ↦ (not_lt_of_ge (high i)) (e ▸ lt)) (1:k))
    exact nz (incl hx)
  have least (j : Fin 9) : u 0 ≤ w j :=
    (sorted (Fin.zero_le (σ.symm j))).trans_eq (congrArg w (σ.apply_symm_apply j))
  refine ⟨D,dim,fun x hx ↦ (cubicHessian_self_zero_iff hom x).mp ?_⟩
  funext j
  change ((hessian G x) *ᵥ x) j = 0
  by_contra value
  let e : Vec k 9 := Pi.single j 1
  have nz : cubicMixedPolar G x e x ≠ 0 := by
    rw [cubicMixedPolar_hessian hom]
    simpa only [e,single_one_dotProduct] using value
  have estimate := cubicMixedPolar_weight weights (supported x hx)
    (show supportedAtWeight w (u 0) e from fun i _ ↦ least i) (supported x hx) nz
  change 1 < u 0+2*u 4 at heavy
  linarith

/-- The three-dimensional geometric fibre of the quotient lifts the
five-space to an eight-dimensional component. This is exactly the input
family of `Claim.maximalLinearComponent`, in the original projective height. -/
theorem nineWeightedFiveSpace_originalSpan {K : Type} [Field K] [NumberField K]
    {F : Poly K 12} {G : Poly K 9} {w : Vec ℝ 9} {A : ℝ} (geo : geoForm 3 F)
    (frame : quotientFrame F A G w) (cod : singularCodim F 3)
    (heavy : 1 < w (Tuple.sort w 0) + 2*w (Tuple.sort w 4)) : spanCase F 4 := by
  let k := Alg K
  obtain ⟨L,onto,values,weights,_,_⟩ := frame
  let P := (L.toMatrix'.map (algebraMap K k)).mulVecLin
  have sur : Function.Surjective P := geometricQuotient_surjective L onto
  have ground : F=linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  have eq : geometric F=linearPullback P (geometric G) := ground ▸ linearPullback_baseChange _ L G
  have g := surjectiveQuotient_geoForm L onto geo values
  have original : normalWeights (geometric G) w := by
    refine ⟨weights.1,fun a ha ↦ weights.2 a ?_⟩
    simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha
  have gh : (geometric G).IsHomogeneous 3 := g.1.map _
  obtain ⟨D,dim,inside⟩ := nineWeighted_singularFiveSpace gh original heavy
  let U := D.comap P
  have dims := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dims
  change 9+finrank k P.ker=12 at dims
  change finrank k D=5 at dim
  have bigger := quotientComap_finrank P sur D
  have ker : finrank k P.ker=3 := by omega
  have size : finrank k U=8 := by
    calc _ = finrank k D+finrank k P.ker := bigger.symm
         _ = _ := by rw [dim,ker]
  have inc : (U : Set _) ⊆ singularCone (geometric F) := by
    rw [eq,singularCone_surjectivePullback P sur]
    exact fun x hx ↦ inside hx
  obtain ⟨d,sd,cd⟩ := cod
  have d8 : d=8 := by omega
  have prime := (subspaceIdeal_dimension U (d:=7) size).1.2.1
  have closed : closedCone (U : Set (Vec (Alg K) 12)) := ⟨subspace_zeroLocus U,fun c x hx ↦ U.smul_mem c hx⟩
  refine ⟨(U : Set (Vec (Alg K) 12)),⟨closed,prime,inc,?_⟩,?_⟩
  · rw [subspace_affineDim,sd,d8,size]
  · rw [Submodule.span_eq,size]

/-- A nonzero ninth Hessian minor at any original geometric point
eliminates all the twelve-coordinate heavy quotient frames. -/
theorem nineHeavyFrame_originalHessian {K : Type} [Field K] [NumberField K] {F : Poly K 12}
    {A : ℝ} (geo : geoForm 3 F) (eff : effective F=9) (heavy : nineHeavyQuotientFrame F A) :
    ∀ x : Vec (Alg K) 12, (hessian (geometric F) x).rank ≤ 8 := by
  obtain ⟨G,w,p,⟨L,onto,values,weights,_,_⟩,largest,_,degree,expensive⟩ := heavy
  let k := Alg K
  let P := (L.toMatrix'.map (algebraMap K k)).mulVecLin
  have ground : F=linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  have eq : geometric F=linearPullback P (geometric G) := ground ▸ linearPullback_baseChange _ L G
  have g := surjectiveQuotient_geoForm L onto geo values
  have r := (surjectiveQuotient_effective L onto values).symm.trans eff
  have bound := (nineHeavyWeights_hessianRanks g r weights p largest (expensive p degree)).2
  intro x
  have gh : (geometric G).IsHomogeneous 3 := g.1.map _
  rw [eq,hessian_linearPullback P gh]
  exact (Matrix.rank_mul_le_left ..).trans ((Matrix.rank_mul_le_right ..).trans (bound (P x)).1)

end DimensionGrowth
