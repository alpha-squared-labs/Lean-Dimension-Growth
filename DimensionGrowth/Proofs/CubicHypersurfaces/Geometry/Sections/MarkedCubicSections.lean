/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.IntegralPlaneSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionRank
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularConeGenerators
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! A plane cubic through a prescribed smooth point and an integral cubic surface through a
prescribed line containing that point (the short-section counts in dimensions five through seven).
The two free columns of the plane can be chosen on fixed integer grids. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

/-- A uniform grid supplies a transverse axis through the marked point.
The polar in its direction controls the other intersections; the
tangent hyperplane at the marked point is excluded separately. -/
theorem smoothPoint_transverseAxis (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F → ∀ x, eval x F = 0 → gradientAt F x ≠ 0 →
      ∃ a : Fin n → Fin (D+1), let u (i) := ((a i).val:k)
        eval u F ≠ 0 ∧ ∃ S : Finset k, S.card = 3 ∧ (∀ t, t ∈ S ↔ eval (t • u+x) F = 0) ∧
          ∀ t ∈ S, eval (t • u+x) (polar F u) ≠ 0 := by
  obtain ⟨D,cert⟩ := cubicParallelOffset_certificate n hn
  refine ⟨D+4,?_⟩
  intro k _ _ _ F hom irr x hx smooth
  have polarNZ : polar F x ≠ 0 := by
    intro z
    have triple := (cubicTriplePoint_iff_vertex hom x).mpr z
    have singular := (pointOrder_two_iff_singular F x).mp (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) triple)
    exact smooth (funext singular.2)
  obtain ⟨P,np,degP,offset⟩ := cert k F hom irr x polarNZ
  let T := linForm (gradientAt F x)
  have valT (v) : eval v T = eval x (polar F v) := by
    rw [eval_polar_eq_dot_gradient]; simp [T,linForm,dot,mul_comm]
  have nt : T ≠ 0 := by
    intro zero
    apply smooth
    funext j
    have z := congrArg (eval (Pi.single j 1 : Vec k n)) zero
    simpa [T,linForm,Pi.single_apply,mul_ite] using z
  have dt : T.totalDegree ≤ 1 := totalDegree_finsetSum_le (fun _ _ ↦ (totalDegree_mul ..).trans (by simp))
  obtain ⟨a,hit⟩ := boundedPolynomialValue (P*F*T) (mul_ne_zero (mul_ne_zero np irr.ne_zero) nt)
    ((totalDegree_mul ..).trans ((Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add degP hom.totalDegree_le)) dt)))
  let u (i : Fin n) := ((a i).val:k)
  change eval u (P*F*T) ≠ 0 at hit
  rw [map_mul,map_mul,valT] at hit
  have out := right_ne_zero_of_mul (left_ne_zero_of_mul hit)
  have simple (t : k) (root : eval (t • u+x) F = 0) : eval (t • u+x) (polar F u) ≠ 0 := by
    by_cases zero : t = 0
    · simpa [zero] using right_ne_zero_of_mul hit
    let y := t • u+x
    have proj : t⁻¹ • x + u = t⁻¹ • y := by simp [y,smul_add,smul_smul,zero,add_comm]
    have on : eval (t⁻¹ • x + u) F = 0 := by rw [proj,hom.eval_smul,show eval y F = 0 from root,mul_zero]
    have transverse := offset u (left_ne_zero_of_mul (left_ne_zero_of_mul hit)) t⁻¹ on
    rw [proj,(cubicPolar_homogeneous hom x).eval_smul] at transverse
    have euler : dot y (gradientAt F y) = 0 := by
      simpa only [dot,gradientAt,map_sum,map_mul,eval_X,map_nsmul,show eval y F = 0 from root,nsmul_zero]
        using congrArg (eval y) hom.sum_X_mul_pderiv
    intro tang
    rw [eval_polar_eq_dot_gradient] at tang
    apply right_ne_zero_of_mul transverse
    rw [eval_polar_eq_dot_gradient]
    change x ⬝ᵥ gradientAt F y = 0
    change (t • u+x) ⬝ᵥ gradientAt F y = 0 at euler
    simpa only [add_dotProduct,smul_dotProduct,show u ⬝ᵥ gradientAt F y = 0 from tang,smul_zero,zero_add] using euler
  let L := Fintype.linearCombination k ![u,x]
  have val (z : Vec k 2) : L z = z 0 • u + z 1 • x := by simp [L,Fintype.linearCombination_apply,Fin.sum_univ_two]
  have dir : L (Pi.single 0 1) = u := by simp [val]
  have chart (t : k) : L ![t,1] = t • u+x := by simp [val]
  let H := linearPullback L F
  have root (t : k) : eval ![t,1] H = eval (t • u+x) F :=
    (eval_linearPullback ..).trans (congrArg (fun v ↦ eval v F) (chart t))
  have deriv : pderiv 0 H = linearPullback L (polar F u) := by
    simpa [H,polar,Pi.single_apply,ite_smul,dir] using polar_linearPullback L F (Pi.single 0 1)
  obtain ⟨S,size,roots⟩ := binaryCubic_simpleRoots (homogeneous_linearPullback L hom)
    (by rwa [eval_linearPullback,dir]) (fun t h ↦ by rw [deriv,eval_linearPullback,chart]; exact simple t ((root t).symm.trans h))
  have zeros (t) := (roots t).trans ((root t).congr_left)
  exact ⟨a,out,S,size,zeros,fun t ht ↦ simple t ((zeros t).mp ht)⟩

/-- The two free columns depend on the marked point, but their integer
grids depend only on the number of coordinates. -/
theorem smoothPoint_integralPlane (m : ℕ) (hm : 3 ≤ m+1) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k (m+1)),
      F.IsHomogeneous 3 → Irreducible F → ∀ x, eval x F = 0 → gradientAt F x ≠ 0 →
      ∃ (a : Fin (m+1) → Fin (D+1)) (c : Fin (m+1) → Fin 10),
        Irreducible (restricted F ![fun i ↦ ((a i).val:k),x,fun i ↦ ((c i).val:k)]) := by
  obtain ⟨D,axis⟩ := smoothPoint_transverseAxis (m+1) (by omega)
  refine ⟨D,?_⟩
  intro k _ _ _ F hom irr x hx smooth
  obtain ⟨a,out,S,size,roots,transverse⟩ := axis k F hom irr x hx smooth
  obtain ⟨c,good⟩ := integralPlane_on_transverseAxis hom irr _ x out S size roots transverse
  exact ⟨a,c,good⟩

/-- In the original field every line through a smooth rational point is
contained in a rational three-space with geometrically integral cubic
restriction. The second vector can even be dependent on the first. -/
theorem smoothPoint_lineIntegralSurface (K : Type) [Field K] [CharZero K] (m : ℕ) (hm : 4 ≤ m+1)
    {F : Poly K (m+1)} (geo : geoForm 3 F) (x y : Vec K (m+1)) (hx : eval x F = 0)
    (smooth : gradientAt F x ≠ 0) :
    ∃ J : Vec K 4 →ₗ[K] Vec K (m+1), Function.Injective J ∧ x ∈ LinearMap.range J ∧
      y ∈ LinearMap.range J ∧ geoForm 3 (linearPullback J F) := by
  classical
  let ι := algebraMap K (Alg K)
  let x' := ι ∘ x
  have on : eval x' (geometric F) = 0 := (MvPolynomial.map_eval ι x F).symm.trans (hx ▸ map_zero ι)
  have regular : gradientAt (geometric F) x' ≠ 0 := by
    intro z
    apply smooth
    funext j
    apply ι.injective
    change ι (eval x (pderiv j F)) = ι 0
    rw [MvPolynomial.map_eval,map_zero]
    simpa only [gradientAt,geometric,pderiv_map,Pi.zero_apply,x',ι] using congrFun z j
  obtain ⟨D,planes⟩ := smoothPoint_integralPlane m (by omega)
  obtain ⟨a,c,good⟩ := planes (Alg K) (geometric F) (geo.1.map ι) geo.2 x' on regular
  let b : Fin 3 → Vec K (m+1) := ![fun j ↦ ((a j).val:K),x,fun j ↦ ((c j).val:K)]
  let T := ternaryFrameMap b
  let b' (i) := ι ∘ b i
  have ext : b' = ![fun j ↦ ((a j).val:Alg K),x',fun j ↦ ((c j).val:Alg K)] := by
    funext i j
    fin_cases i <;> simp [b',b,x',Function.comp_def,ι]
  have over : Irreducible (restricted (geometric F) b') := ext ▸ good
  have plane : Irreducible (geometric (linearPullback T F)) := by
    change Irreducible (MvPolynomial.map ι (linearPullback (ternaryFrameMap b) F))
    rwa [← restricted_eq_linearPullback,restricted_map]
  have inj' : Function.Injective (ternaryFrameMap b') := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro z hz
    rw [restricted_eq_linearPullback] at over
    apply ternaryCubic_noVertex (homogeneous_linearPullback _ (geo.1.map ι)) over
    change polar (linearPullback (ternaryFrameMap b') (geometric F)) z = 0
    rw [polar_linearPullback,hz]; simp [polar]
  have ind : LinearIndependent K b := (linearIndependent_algebraMap_comp_iff (S := Alg K) (v := b)).mp
    (Matrix.mulVec_injective_iff.mp inj')
  have inj : Function.Injective T := Matrix.mulVec_injective_iff.mpr ind
  have rank := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun K)
  obtain ⟨w,out,inside⟩ : ∃ w ∉ LinearMap.range T, y ∈ LinearMap.range T ∨ y = w := by
    by_cases mem : y ∈ LinearMap.range T
    · obtain ⟨w,hw⟩ := (LinearMap.range T).exists_of_finrank_lt (by rw [rank,finrank_fin_fun]; omega)
      exact ⟨w,by simpa using hw 1 one_ne_zero,Or.inl mem⟩
    · exact ⟨y,mem,Or.inr rfl⟩
  let J := extendTernaryFrame T w
  have sub : LinearMap.range T ≤ LinearMap.range J := by
    rintro _ ⟨v,hv⟩
    exact ⟨cubicInfinity K v,(extendTernaryFrame_infinity T w v).trans hv⟩
  have marked : x ∈ LinearMap.range T := ⟨Pi.single 1 1,by
    funext j; simp [T,b,ternaryFrameMap,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]⟩
  have second : y ∈ LinearMap.range J := by
    rcases inside with mem | eq
    · exact sub mem
    · exact ⟨Fin.cons 1 0,by simp [eq,J,extendTernaryFrame_apply,Fin.tail_cons]⟩
  have hom := homogeneous_linearPullback J geo.1
  refine ⟨J,extendTernaryFrame_injective inj out,sub marked,second,hom,?_⟩
  apply cubic_irreducible_of_linearSection (((cubicInfinity K).toMatrix'.map ι).mulVecLin) (hom.map ι)
  rwa [← linearPullback_baseChange,show J = _ from rfl,extendTernaryFrame_boundary]

end DimensionGrowth
