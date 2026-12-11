/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySpecializationHeight
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySingleTransform
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount

/-! The actual tangential subspace in the number-field presentation of `Claim.largeTernaryBlock`
has a basis of integral vectors of width polynomial in the original cubic.
The bound includes any number of vertex coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Every given presentation has a polynomially bounded frame of its own
tangential space. The presentation map itself can have arbitrary height. -/
theorem largeTernary_tangentIntegralFrame (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 5≤n) :
    ∃ C A : ℝ,0<C ∧ 0<A ∧ ∀ (m : ℕ),6≤m → ∀ (F : Poly K n),geoForm 3 F →
      ∀ (L : Vec K n →ₗ[K] Vec K (m+3)),Function.Surjective L →
      ∀ (M : Mat K m),M.IsSymm → M.det≠0 → ∀ (B : Fin m → Poly K 3),(∀ i,(B i).IsHomogeneous 2) →
      ∀ (c : Poly K 3),c.IsHomogeneous 3 →
      2≤finrank K (Submodule.span K (Set.range (quadricZeroCentreRestriction B))) →
      (∀ x,eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (front (n:=3) (L x)) (back (m:=m) (L x))) →
      let N := (LinearMap.funLeft K K (Fin.natAdd m : Fin 3 → Fin (m+3))).comp L
      singularCodim F 3 ∧ finrank K N.ker+3=n ∧ planeHeight N.ker≤C*coeffHeight F^A ∧
      ∃ b : Basis (Fin (n-3)) K N.ker,∀ i,(b i : Vec K n)∈integralBox K n (C*coeffHeight F^A) := by
  obtain ⟨D,A,pos,exp,height⟩ := maximalSingularQuadricSpan_height K n (n-3) (by omega) large
  obtain ⟨d,_,mins⟩ := minimaProduct_le_planeHeight K n
  let C := (2 * max 1 d)*D
  have mult : 1≤2*max 1 d := by linarith [le_max_left (1:ℝ) d]
  refine ⟨C,A,mul_pos (zero_lt_one.trans_le mult) pos,exp,?_⟩
  intro m hm F geo L onto M sym det B bh c ch rk form N
  obtain ⟨codim,belongs,_,_⟩ := largeTernary_originalTangentComponent hm geo.1 L onto M sym det B bh c ch rk form
  have sur : Function.Surjective N := by
    intro t
    obtain ⟨x,hx⟩ := onto (Fin.append (0:Vec K m) t)
    exact ⟨x,by change back (m:=m) (L x)=t; rw [hx];exact funext (Fin.append_right _ _)⟩
  have width := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at width
  have eq : finrank K N.ker=n-3 := by omega
  have bound := height F N.ker geo.1 (fun h ↦ geo.2.ne_zero (by simp [h,geometric])) codim eq belongs
  have scale : D≤C := le_mul_of_one_le_left pos.le mult
  refine ⟨codim,by omega,bound.trans (mul_le_mul_of_nonneg_right scale (Real.rpow_nonneg (Height.mulHeight_pos _).le _)),?_⟩
  obtain ⟨b,hb⟩ := relativeMinimumBasis N.ker
  refine ⟨b.reindex (finCongr eq),fun i ↦ ?_⟩
  let j := (finCongr eq).symm i
  have boxes := hb j
  have minle : relMinimum N.ker (j.val+1)≤∏ i : Fin (finrank K N.ker),relMinimum N.ker (i.val+1) :=
    calc _ = ∏ i ∈ ({j} : Finset _),relMinimum N.ker (i.val+1) := by simp
         _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
           (fun i _ ↦ zero_le_one.trans (relMinimum_one_le N.ker (by omega) (by omega)))
           (fun i _ _ ↦ relMinimum_one_le N.ker (by omega) (by omega))
  have cap : 2*relMinimum N.ker (j.val+1)≤C*coeffHeight F^A := calc
    _ ≤ 2*(d*planeHeight N.ker) := by linarith [minle.trans (mins N.ker)]
    _ ≤ 2*(max 1 d*(D*coeffHeight F^A)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (le_max_right ..) bound (Height.mulHeight_pos _).le (zero_le_one.trans (le_max_left ..))
    _ = _ := by dsimp only [C];ring
  rw [Basis.reindex_apply]
  exact ⟨boxes.1,fun a v ↦ (boxes.2 a v).trans cap⟩

/-- The public `Claim.largeTernaryBlock` shape supplies a quotient in the original variables with
the same finite component and integral basis estimates. -/
theorem largeTernary_rationalTangentFrame (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 5≤n) :
    ∃ C A : ℝ,0<C ∧ 0<A ∧ ∀ (m : ℕ),6≤m → ∀ (F : Poly K n),geoForm 3 F → ternaryBlock F m false →
      ∃ (L : Vec K n →ₗ[K] Vec K (m+3)) (M : Mat K m) (B : Fin m → Poly K 3) (c : Poly K 3),
      Function.Surjective L ∧ M.IsSymm ∧ M.det≠0 ∧ (∀ i,(B i).IsHomogeneous 2) ∧ c.IsHomogeneous 3 ∧
      2≤finrank K (Submodule.span K (Set.range (quadricZeroCentreRestriction B))) ∧
      (∀ x,eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (front (n:=3) (L x)) (back (m:=m) (L x))) ∧
      let N := (LinearMap.funLeft K K (Fin.natAdd m : Fin 3 → Fin (m+3))).comp L
      singularCodim F 3 ∧ finrank K N.ker+3=n ∧ planeHeight N.ker≤C*coeffHeight F^A ∧
      ∃ b : Basis (Fin (n-3)) K N.ker,∀ i,(b i : Vec K n)∈integralBox K n (C*coeffHeight F^A) := by
  obtain ⟨C,A,cp,ap,frame⟩ := largeTernary_tangentIntegralFrame K n large
  refine ⟨C,A,cp,ap,?_⟩
  rintro m hm F geo ⟨M,B,c,sym,det,bh,ch,rk,_,P,onto,model⟩
  let e := splitEndpointCoordinates K m 3
  let L := e.symm.toLinearMap.comp P
  have sur : Function.Surjective L := e.symm.surjective.comp onto
  have ind : 2≤finrank K (Submodule.span K (Set.range (quadricZeroCentreRestriction B))) := by rwa [←tailRestriction_eq B]
  have form (x) : eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (front (n:=3) (L x)) (back (m:=m) (L x)) := by
    have eq : e (L x)=P x := e.apply_symm_apply _
    change eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (e (L x)).1 (e (L x)).2
    rw [eq]
    exact model x
  exact ⟨L,M,B,c,sur,sym,det,bh,ch,ind,form,frame m hm F geo L sur M sym det B bh c ch ind form⟩

end DimensionGrowth
