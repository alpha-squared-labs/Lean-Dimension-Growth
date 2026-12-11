/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Loss from deleting the complement of the residual open at the original
prime in the quadric-span count in effective rank at least ten. Individual hyperplanes can be geometric. -/

public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical

namespace DimensionGrowth

/-- A hyperplane cuts an irreducible cubic properly. The grid constant is
independent of the field, the linear functional and the grid coordinates. -/
theorem cubicHyperplane_grid (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F → ∀ (U : Submodule k (Vec k n)), U ≠ ⊤ →
      ∀ (G : Fin n → Finset k) (L : ℕ), 1 ≤ L → (∀ i, (G i).card ≤ L) →
      CardBound ({x | eval x F=0 ∧ x∈U} ∩ gridSet G) (c*(L:ℝ)^(n-2)) := by
  obtain ⟨c,grid⟩ := constructibleGrid_bound (max n 3) n
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro k _ _ F hom irr U proper G L positive sides
  obtain ⟨l,nl,ker⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr proper)
  let g := functionalPolynomial l
  have nonzero : g ≠ 0 := by
    intro zero
    apply nl
    exact LinearMap.ext fun x ↦ (eval_functionalPolynomial l x).symm.trans
      (show eval x g=0 by rw [zero,map_zero])
  have primeTo : ¬F ∣ g := by
    intro divides
    have deg := (totalDegree_le_of_dvd_of_isDomain divides nonzero).trans (functionalPolynomial_hom l).totalDegree_le
    rw [hom.totalDegree irr.ne_zero] at deg
    omega
  let Y := {x : Vec k n | eval x F=0 ∧ eval x g=0}
  have dimension : dimAtMost Y (n-2:ℕ) := by
    rcases Set.eq_empty_or_nonempty Y with empty | nonempty
    · exact Or.inl empty
    · obtain ⟨d,dim,le⟩ := properIntersection_dimension F g irr primeTo Y nonempty (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2)
      exact Or.inr ⟨d,dim,by exact_mod_cast (show d ≤ n-2 by omega)⟩
  have degree : g.totalDegree ≤ 3 := (functionalPolynomial_hom l).totalDegree_le.trans (by decide)
  have complexityY : complexity Y (max n 3) := by
    let V : Chart k n := ⟨[F,g],[]⟩
    refine ⟨le_max_left ..,[V],by simp,?_,?_⟩
    · simp only [List.mem_singleton,forall_eq]
      exact ⟨by simp [V],by simp [V,hom.totalDegree_le,degree]⟩
    · ext; simp [Y,V,Chart.carrier]
  apply ((grid k Y G (n-2) L positive complexityY dimension sides).weaken
    (mul_le_mul_of_nonneg_right (le_max_right 1 c) (by positivity))).subset
  exact fun x ⟨⟨zero,mem⟩,gx⟩ ↦ ⟨⟨zero,(eval_functionalPolynomial l x).trans (ker mem)⟩,gx⟩

/-- Original integral cubic zeros reducing outside the given open. The
explicit norm threshold makes reduction injective on each coordinate. -/
theorem deletedEndpointBox_bound (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 2 ≤ n)
    (A : ℝ) (ha : 1 ≤ A) : ∃ C > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ (J : Ideal (𝓞 K)) [J.IsMaximal],
      (2:ℝ)^finrank ℚ K*(A*B) < J.absNorm →
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n) (H : Submodule (Alg (𝓞 K ⧸ J)) (Vec (Alg (𝓞 K ⧸ J)) n))
        (O : Set (Vec (Alg (𝓞 K ⧸ J)) n)), geoForm 3 (map (Ideal.Quotient.mk J) F) →
        admissibleOpen H O b →
        CardBound {x : Vec (𝓞 K) n | (fun i ↦ (x i : K)) ∈ integralBox K n (A*B) ∧
          eval x F=0 ∧ ¬geomGrid O ((Ideal.Quotient.mk J) ∘ x)} (C*B^((n:ℝ)-2)) := by
  obtain ⟨c,c1,grid⟩ := cubicHyperplane_grid n
  let D := (3:ℝ)^finrank ℚ K*A
  have d1 : 1≤D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ha
  let M := ((b:ℝ)+1)*c
  have mp : 0<M := mul_pos (by positivity) (zero_lt_one.trans_le c1)
  refine ⟨M*D^(n-2),mul_pos mp (pow_pos (zero_lt_one.trans_le d1) _),?_⟩
  intro B hb J _ diam
  let := Ideal.Quotient.field J
  intro F H O geo openSet
  have wb := one_le_mul_of_one_le_of_one_le ha hb
  have side : CardBound {x : 𝓞 K | integralWidth (x:K) (A*B)} (D*B) := by
    simpa [D,max_eq_right wb,←mul_assoc] using
      idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 (A*B) (zero_le_one.trans wb)
  let T := side.1.toFinset
  let L := max 1 T.card
  have tc : (T.card:ℝ)≤D*B := by simpa only [T,←Set.ncard_eq_toFinset_card] using side.2
  have lc : (L:ℝ)≤D*B := by
    dsimp only [L]; rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le d1 hb) tc
  let k := 𝓞 K ⧸ J
  let red := Ideal.Quotient.mk J
  let ι := algebraMap k (Alg k)
  let ρ : 𝓞 K →+* Alg k := ι.comp red
  let z (x : Vec (𝓞 K) n) := ρ ∘ x
  let f := geometric (map red F)
  let G : Fin n → Finset (Alg k) := fun _ ↦ T.image ρ
  obtain ⟨_,V,_,length,planes,openEq,_⟩ := openSet
  let bad := {y : Vec (Alg k) n | eval y f=0 ∧ y∉O} ∩ gridSet G
  let part (i : Fin V.length) := {y : Vec (Alg k) n | eval y f=0 ∧ y∈V.get i} ∩ gridSet G
  have each (i : Fin V.length) : CardBound (part i) (c*(L:ℝ)^(n-2)) := by
    have hd := planes _ (List.get_mem V i)
    have proper : V.get i ≠ ⊤ := by intro eq; rw [eq,finrank_top,finrank_fin_fun] at hd; omega
    exact grid (Alg k) f (geo.1.map ι) geo.2 _ proper G L (le_max_left ..)
      (fun _ ↦ Finset.card_image_le.trans (le_max_right ..))
  have bound := cardBound_of_finite_cover bad part (by
    rintro y ⟨⟨zero,outside⟩,gy⟩
    have hit : ∃ U∈V, y∈U := by
      by_contra! miss
      exact outside (openEq ▸ miss)
    obtain ⟨U,hU,mem⟩ := hit
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hU
    exact ⟨i,⟨zero,mem⟩,gy⟩) each
  let S := {x : Vec (𝓞 K) n | (fun i ↦ (x i:K)) ∈ integralBox K n (A*B) ∧
    eval x F=0 ∧ ¬geomGrid O (red ∘ x)}
  have inj : Set.InjOn z S := by
    intro x hx y hy eq
    funext i
    apply reduction_injective_on_coset (⊤ : Ideal (𝓞 K)) J 0 (zero_le_one.trans wb)
      (Ideal.isCoprime_iff_sup_eq.mpr (by simp)) (by simpa using diam)
    · exact ⟨Submodule.mem_top,hx.1.1 i,hx.1.2 i⟩
    · exact ⟨Submodule.mem_top,hy.1.1 i,hy.1.2 i⟩
    · exact ι.injective (congrFun eq i)
  have maps : Set.MapsTo z S bad := by
    intro x hx
    have val : ι (red (eval x F))=eval (z x) f :=
      (congrArg ι (MvPolynomial.map_eval red x F)).trans (MvPolynomial.map_eval ι (red ∘ x) (map red F))
    refine ⟨⟨val.symm.trans ?_,hx.2.2⟩,fun i ↦ Finset.mem_image_of_mem ρ
      (side.1.mem_toFinset.mpr ⟨hx.1.1 i,hx.1.2 i⟩)⟩
    rw [hx.2.1,map_zero,map_zero]
  have dim : (n:ℝ)-2=((n-2:ℕ):ℝ) := by rw [Nat.cast_sub hn]; norm_num
  rw [dim,Real.rpow_natCast]
  refine ⟨Set.Finite.of_injOn maps inj bound.1,?_⟩
  apply (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn z maps inj bound.1)).trans (bound.2.trans ?_)
  rw [Fintype.card_fin]
  calc (V.length:ℝ)*(c*(L:ℝ)^(n-2)) ≤ ((b:ℝ)+1)*(c*(L:ℝ)^(n-2)) :=
         mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr length).trans (by linarith)) (by positivity)
       _ = M*(L:ℝ)^(n-2) := by dsimp only [M]; ring
       _ ≤ M*(D*B)^(n-2) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lc _) mp.le
       _ = _ := by rw [mul_pow]; ring

/-- At the prime scale used in the shift argument, the injectivity threshold
holds uniformly for every sufficiently large box. -/
theorem deletedEndpointBox_dyad (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 2 ≤ n)
    (A : ℝ) (ha : 1 ≤ A) : ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀,
      ∀ (J : Ideal (𝓞 K)) (dyad : J ∈ primeDyad K (B^(6/5:ℝ))),
      letI : J.IsMaximal := dyad.2.1.isMaximal dyad.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n) (H : Submodule (Alg (𝓞 K ⧸ J)) (Vec (Alg (𝓞 K ⧸ J)) n))
        (O : Set (Vec (Alg (𝓞 K ⧸ J)) n)), geoForm 3 (map (Ideal.Quotient.mk J) F) →
        admissibleOpen H O b →
        CardBound {x : Vec (𝓞 K) n | (fun i ↦ (x i:K)) ∈ integralBox K n (A*B) ∧
          eval x F=0 ∧ ¬geomGrid O ((Ideal.Quotient.mk J) ∘ x)} (C*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,bound⟩ := deletedEndpointBox_bound K n b hn A ha
  obtain ⟨B₀,large⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop
    ((2:ℝ)^finrank ℚ K*A)).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨c,cp,B₀,?_⟩
  intro B high J dyad
  let : J.IsMaximal := dyad.2.1.isMaximal dyad.1
  obtain ⟨room,bo⟩ := large B high
  have bp := zero_lt_one.trans_le bo
  apply bound B bo J
  calc (2:ℝ)^finrank ℚ K*(A*B) = ((2:ℝ)^finrank ℚ K*A)*B := by ring
       _ < B^(1/5:ℝ)*B := mul_lt_mul_of_pos_right room bp
       _ = B^(6/5:ℝ) := by rw [←Real.rpow_add_one bp.ne']; norm_num
       _ ≤ _ := dyad.2.2.1

end DimensionGrowth
