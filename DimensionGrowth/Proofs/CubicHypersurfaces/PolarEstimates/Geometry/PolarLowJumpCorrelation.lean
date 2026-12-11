/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarResidueGraphRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJumpShiftCount
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftPrimeAveraging

/-! Summing the three low polar jumps on the original integral displacement
lattice. The two exceptional slice costs are exactly covered by one and
three short-coordinate savings, respectively. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth

theorem polarDimension_dichotomy {k : Type} [Field k] [Infinite k] {n : ℕ}
    (S : Set (Vec k n)) (e : ℕ) : affineDim S≤e ∨ ↑(e+1)≤affineDim S := by
  rcases dimAtMost_of_affineDim_le S ((affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n)) with h|⟨r,dim,_⟩
  · exact Or.inl (affineDim_le_of_dimAtMost (Or.inl h : dimAtMost S e))
  · rcases le_or_gt r e with small|big
    · left;rw [dim];exact_mod_cast small
    · right;rw [dim];exact_mod_cast (show e+1≤r by omega)

private theorem polarLowRowBudget {α : Type*} {n j : ℕ} (room : j≤n)
    {B a c : ℝ} (bp : 0<B) (cp : 0≤c) (D : Finset α) (g : α→ℝ)
    (card : (D.card:ℝ)≤a*(B^(1/5:ℝ))^(n-j))
    (row : ∀ h∈D,g h≤c*B^((n:ℝ)-16/5+(j:ℝ)/5)) :
    (∑ h∈D,g h)/(B^(1/5:ℝ))^n≤(a*c)*B^((n:ℝ)-16/5) := by
  let L := B^(1/5:ℝ)
  have scale : L^(n-j)*B^((n:ℝ)-16/5+(j:ℝ)/5)=L^n*B^((n:ℝ)-16/5) := by
    simp only [L,←Real.rpow_natCast (B^(1/5:ℝ)),←Real.rpow_mul bp.le,←Real.rpow_add bp,Nat.cast_sub room]
    congr 1
    ring
  apply (div_le_iff₀ (pow_pos (Real.rpow_pos_of_pos bp _) n)).mpr
  calc _ ≤ ∑ _h∈D,c*B^((n:ℝ)-16/5+(j:ℝ)/5) := Finset.sum_le_sum row
       _ = (D.card:ℝ)*(c*B^((n:ℝ)-16/5+(j:ℝ)/5)) := by simp
       _ ≤ (a*L^(n-j))*(c*B^((n:ℝ)-16/5+(j:ℝ)/5)) :=
           mul_le_mul_of_nonneg_right card (mul_nonneg cp (Real.rpow_nonneg bp.le _))
       _ = _ := by linear_combination a*c*scale

/-- In n=6+(s+1) variables, sum the actual finite autocorrelations over
any set of nonvertex shifts for which the affine polar singular cone has
dimension at most (s+1)+2. In addition to a bounded specialization integer
one needs only the generic and reduced ambient singular bounds. -/
theorem polarLowJump_correlationAverage (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (s : ℕ) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ E p₀ : ℕ, ∃ B₀ : ℝ, ∀ T ≥ (2:ℝ), ∀ F : Poly (𝓞 K) (6+(s+1)),
      F.IsHomogeneous 3 → (∀ i,integralWidth (F.coeff i:K) T) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^E ∧
        ∀ B ≥ B₀, ∀ (t : ℝ) (_ht : 0<t), t^(finrank ℚ K)=B →
        (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
        let L := B^(1/5:ℝ)
        ∀ (I J : Ideal (𝓞 K)) (_sm : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I → z∉J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)], p₀<ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
        ∀ ψ : AddChar (𝓞 K ⧸ J) ℂ, ψ≠1 →
        let red := Ideal.Quotient.mk J
        let G := map red F
        affineDim (singularCone (geometric (map (algebraMap (𝓞 K) K) F)))≤↑(s+1) →
        affineDim (singularCone (geometric G))≤↑(s+1) →
        ∀ D : Finset (Vec (𝓞 K) (6+(s+1))), (∀ h∈D,h∈shiftPool (K:=K) (6+(s+1)) I (A*B) ∧
          polar G (red ∘ h)≠0 ∧ geomGrid {v | affineDim (polarInfinity (geometric G) v)≤↑((s+1)+2)} (red ∘ h)) →
        ∀ f : Vec (𝓞 K) (6+(s+1)) →₀ ℝ, (∀ x,f x=cutoffProduct b u t x*centeredReal G (red ∘ x)) →
          (∑ h∈D,|finiteShiftPair f f h|)/L^(6+(s+1))≤C*B^(((6+(s+1):ℕ):ℝ)-16/5) := by
  let e := s+1
  let n := 6+e
  obtain ⟨a,ap,p₀,B₀,first⟩ := polarSlice_stratumCorrelation slice weil budget K 5 s (by decide) true b u w hw A ao
  obtain ⟨b₁,bp₁,p₁,B₁,second⟩ := polarSlice_stratumCorrelation slice weil budget K 5 s (by decide) false b u w hw A ao
  obtain ⟨c,cp,p₂,B₂,third⟩ := polarSlice_stratumCorrelation slice weil budget K 4 (s+1) (by decide) false b u w hw A ao
  rw [show (4+1)+((s+1)+1)=n by dsimp [n,e];omega] at third
  obtain ⟨H,ho,E,B₃,count⟩ := polarJump_originalShifts K n A ao
  let a₀ := ((3:ℝ)^finrank ℚ K)^n*A^n
  have hp := zero_le_one.trans ho
  have ao' := zero_le_one.trans ao
  have nonneg : 0≤a₀ := by positivity
  refine ⟨a₀*a+H*b₁+H*c,by positivity,E,max p₀ (max p₁ p₂),max (max B₀ B₁) (max B₂ (max 1 B₃)),?_⟩
  intro T two F hom coeff
  obtain ⟨z,nz,size,keep⟩ := count T two F hom coeff
  refine ⟨z,nz,size,?_⟩
  intro B high t ht vol width L I J sm big ne unit
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ char card ψ nt red G dim redDim D inside f val
  obtain ⟨⟨h₀,h₁⟩,h₂,h',h₃⟩ := max_le_iff.mp high |>.imp max_le_iff.mp (fun h ↦ (max_le_iff.mp h).imp id max_le_iff.mp)
  have bp := zero_lt_one.trans_le h'
  have lp : 1≤L := Real.one_le_rpow h' (by norm_num)
  have ll : I∈primeDyad K (B^(1-1/5:ℝ)) := by norm_num;exact sm
  have up : J∈primeDyad K (B^(1+1/5:ℝ)) := by norm_num;exact big
  have jumps := keep B h₃ (1/5) (by norm_num) I J ll up ne unit e
  let X (h : Vec (𝓞 K) n) := polarInfinity (geometric G) (algebraMap _ (Alg (𝓞 K ⧸ J)) ∘ (red ∘ h))
  let Y (h : Vec (𝓞 K) n) := |finiteShiftPair f f h|
  let U := D.filter (fun h ↦ affineDim (X h)≤e)
  let V := D.filter (fun h ↦ ¬affineDim (X h)≤e)
  let V₁ := V.filter (fun h ↦ affineDim (X h)≤↑(e+1))
  let V₂ := V.filter (fun h ↦ ¬affineDim (X h)≤↑(e+1))
  have box (h) (hd : h∈D) (i) := show h i∈I ∧ integralWidth (h i:K) (A*B)
    from ⟨(inside h hd).1.1 i,(inside h hd).1.2.1 i,(inside h hd).1.2.2 i⟩
  have pool : (U:Set _)⊆shiftPool (K:=K) n I (A*B) := fun h hd ↦ (inside h (Finset.mem_filter.mp hd).1).1
  have normI : 0<(I.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le sm.2.2.1
  have sz : B/I.absNorm≤L := (div_le_iff₀ normI).mpr <| calc
    B = L*B^(4/5:ℝ) := by dsimp only [L];rw [←Real.rpow_add bp];norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left sm.2.2.1 (zero_le_one.trans lp)
  have bound := shiftPool_count n sm.1 (mul_nonneg ao' bp.le) (one_le_mul_of_one_le_of_one_le ao lp)
    (show A*B/I.absNorm≤A*L by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left sz ao')
  have cardU : (U.card:ℝ)≤a₀*L^n := by simpa only [Set.ncard_coe_finset,a₀,mul_pow,mul_assoc] using (bound.subset pool).2
  have cardV (W : Finset (Vec (𝓞 K) n)) (q : ℕ) (pos : 1≤q) (room : q+1≤n)
      (inc : ∀ h∈W,h∈D ∧ ↑(e+q)≤affineDim (X h)) : (W.card:ℝ)≤H*L^(n-(if q=1 then 1 else q+1)) := by
    have res := (jumps q dim pos room).subset (S:=(W:Set _)) (fun h hh ↦ ⟨(inside h (inc h hh).1).1,(inc h hh).2⟩)
    simpa only [Set.ncard_coe_finset] using res.2
  have secondMem (h) (hh : h∈V₁) := (Finset.mem_filter.mp hh)
  have thirdMem (h) (hh : h∈V₂) := (Finset.mem_filter.mp hh)
  have dimG := dimAtMost_of_affineDim_le _ redDim
  have card₁ : (V₁.card:ℝ)≤H*L^(n-1) := cardV V₁ 1 (by decide) (by dsimp [n,e];omega) (fun h hh ↦
    ⟨(Finset.mem_filter.mp (secondMem h hh).1).1,(polarDimension_dichotomy (X h) e).resolve_left (Finset.mem_filter.mp (secondMem h hh).1).2⟩)
  have card₂ : (V₂.card:ℝ)≤H*L^(n-3) := cardV V₂ 2 (by decide) (by dsimp [n,e];omega) (fun h hh ↦
    ⟨(Finset.mem_filter.mp (thirdMem h hh).1).1,(polarDimension_dichotomy (X h) (e+1)).resolve_left (thirdMem h hh).2⟩)
  have r₀ := first B h₀ t ht vol width I J sm big ne.symm ((le_max_left ..).trans_lt char) card ψ nt G (hom.map _)
  have r₁ := second B h₁ t ht vol width I J sm big ne.symm ((le_max_left ..).trans_lt ((le_max_right ..).trans_lt char)) card ψ nt G (hom.map _)
  have r₂ := third B h₂ t ht vol width I J sm big ne.symm ((le_max_right ..).trans_lt ((le_max_right ..).trans_lt char)) card ψ nt G (hom.map _)
  have row₀ : (∑ h∈U,Y h)/L^n≤a₀*a*B^((n:ℝ)-16/5) := by
    apply polarLowRowBudget (j:=0) (Nat.zero_le _) bp ap U Y (by simpa only [Nat.sub_zero] using cardU)
    intro h hh
    obtain ⟨hd,level⟩ := Finset.mem_filter.mp hh
    have raw := r₀ h (box h hd) (inside h hd).2.1 dimG (by simpa only [ite_true,Nat.add_zero] using dimAtMost_of_affineDim_le _ level) f val
    rw [show (n:ℝ)-16/5+((0:ℕ):ℝ)/5=((s+1:ℕ):ℝ)+polarSliceExponent 6 true by dsimp [n,e,polarSliceExponent];push_cast;ring]
    exact raw
  have row₁ : (∑ h∈V₁,Y h)/L^n≤H*b₁*B^((n:ℝ)-16/5) := by
    apply polarLowRowBudget (j:=1) (by dsimp [n,e];omega) bp bp₁ V₁ Y card₁
    intro h hh
    have ⟨hv,level⟩ := secondMem h hh
    have hd := (Finset.mem_filter.mp hv).1
    have raw := r₁ h (box h hd) (inside h hd).2.1 dimG (by simpa only [Bool.false_eq_true,ite_false] using dimAtMost_of_affineDim_le _ level) f val
    rw [show (n:ℝ)-16/5+((1:ℕ):ℝ)/5=((s+1:ℕ):ℝ)+polarSliceExponent 6 false by dsimp [n,e,polarSliceExponent];push_cast;ring]
    exact raw
  have row₂ : (∑ h∈V₂,Y h)/L^n≤H*c*B^((n:ℝ)-16/5) := by
    apply polarLowRowBudget (j:=3) (by dsimp [n,e];omega) bp cp V₂ Y card₂
    intro h hh
    have hd := (Finset.mem_filter.mp (thirdMem h hh).1).1
    have relax : affineDim (singularCone (geometric G))≤↑(e+1) :=
      redDim.trans (by exact_mod_cast (show e≤e+1 by omega))
    have level : affineDim (X h)≤↑(e+2) := (inside h hd).2.2
    have raw := r₂ h (box h hd) (inside h hd).2.1 (dimAtMost_of_affineDim_le _ relax)
      (by simpa only [Bool.false_eq_true,ite_false] using dimAtMost_of_affineDim_le _ level) f val
    rw [show (n:ℝ)-16/5+((3:ℕ):ℝ)/5=((s+1+1:ℕ):ℝ)+polarSliceExponent 5 false by dsimp [n,e,polarSliceExponent];push_cast;ring]
    exact raw
  have divide : (∑ h∈U,Y h)+(∑ h∈V,Y h)=∑ h∈D,Y h := Finset.sum_filter_add_sum_filter_not D _ _
  have divideV : (∑ h∈V₁,Y h)+(∑ h∈V₂,Y h)=∑ h∈V,Y h := Finset.sum_filter_add_sum_filter_not V _ _
  change (∑ h∈D,Y h)/L^n≤_
  rw [←divide,←divideV,add_div,add_div]
  exact (add_le_add row₀ (add_le_add row₁ row₂)).trans_eq (by ring)

end DimensionGrowth
