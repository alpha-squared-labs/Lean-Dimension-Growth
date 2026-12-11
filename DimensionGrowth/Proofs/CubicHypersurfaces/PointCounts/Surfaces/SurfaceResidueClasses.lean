/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedSurfaceReduction
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineLineBox
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffinePolynomialTests
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.Polynomial.Roots

/-! The ordinary and exceptional classes in the strong coefficient-height cutoff. A line is allowed to
be geometric. Each such line contains at most q affine residue vectors;
the whole surface contains O(q²) of them. -/

public noncomputable section
open Module MvPolynomial
open scoped BigOperators Classical
namespace DimensionGrowth

/-- The residue condition passed to the ordinary component estimates. -/
@[expose] def ordinaryCubicResidue {k : Type} [Field k] (h : Poly k 3) (a : Vec k 3) : Prop :=
  ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k, eval (t • v + algebraMap k (Alg k) ∘ a) (geometric h) ≠ 0

/-- The affine geometric line responsible for failure of the ordinary
Taylor test closes to a projective line on the same cubic surface. -/
theorem affineLine_projectiveClosure {k : Type} [Field k] [Infinite k] {f : Poly k 3}
    (deg : f.totalDegree = 3) (a v : Vec k 3) (nv : v ≠ 0) (on : ∀ t : k, eval (t • v+a) f = 0) :
    ∃ U ∈ surfaceLines (affineCubicClosure f 1 0), Fin.snoc a 1 ∈ U := by
  let x := Fin.snoc (α := fun _ ↦ k) a 1
  let y := Fin.snoc (α := fun _ ↦ k) v 0
  let F := affineCubicClosure f 1 0
  let L : Vec k 2 →ₗ[k] Vec k 4 :=
    { toFun := fun b ↦ b 0 • x+b 1 • y
      map_add' := fun b c ↦ by simp [add_smul]; abel
      map_smul' := fun z b ↦ by simp [smul_add,smul_smul] }
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro b eq
    have b0 : b 0 = 0 := by simpa only [L,x,y,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,
      Fin.snoc_last,smul_eq_mul,mul_zero,mul_one,add_zero,Pi.zero_apply] using congrFun eq (Fin.last 3)
    obtain ⟨i,ni⟩ := Function.ne_iff.mp nv
    have b1 : b 1 = 0 := (mul_eq_zero.mp (show b 1*v i = 0 by
      simpa [L,x,y,b0] using congrFun eq i.castSucc)).resolve_right ni
    funext j; fin_cases j <;> assumption))
  have affine (b c : k) (nb : b ≠ 0) : eval (b • x+c • y) F = 0 := by
    let z := (c/b) • v+a
    have repr : b • x+c • y = b • Fin.snoc (α := fun _ ↦ k) z 1 := by
      funext i
      cases i using Fin.lastCases with
      | last => simp only [x,y,Pi.add_apply,Pi.smul_apply,Fin.snoc_last,smul_zero,add_zero]
      | cast i =>
        simp only [x,y,z,Pi.add_apply,Pi.smul_apply,Fin.snoc_castSucc,smul_eq_mul]
        field_simp; ring
    rw [repr,(affineCubicClosure_homogeneous f 1 0).eval_smul]
    have atOne : eval (Fin.snoc z 1) F = 0 := by simpa [F,on,z] using affineCubicClosure_chartValue f deg 1 0 z
    rw [atOne,mul_zero]
  refine ⟨L.range,⟨(LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k),?_⟩,?_⟩
  · rintro _ ⟨b,rfl⟩
    let P := aeval (fun i ↦ Polynomial.X*Polynomial.C (x i)+Polynomial.C (b 1*y i)) F
    have value (t : k) : P.eval t = eval (t • x+b 1 • y) F := by
      change Polynomial.evalRingHom t (eval₂Hom Polynomial.C _ F) = _
      rw [map_eval₂Hom,show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k by ext s; simp]
      simp [Pi.add_def,Pi.smul_def,smul_eq_mul]
      exact congrArg (fun z ↦ eval z F) (funext fun i ↦ congrArg (· + b 1*y i) (mul_comm (x i) t))
    have zero := P.eq_zero_of_infinite_isRoot ((Set.finite_singleton (0:k)).infinite_compl.mono
      (fun t ht ↦ (value t).trans (affine t (b 1) ht)))
    change eval (b 0 • x+b 1 • y) F = 0
    rw [← value,zero,Polynomial.eval_zero]
  · exact ⟨![1,0],by simp [L,x]⟩

/-- Each geometric line meets the original residue vectors in at most q
points. Its separating coordinate need not be defined on any chosen
line parametrization over the residue field. -/
theorem geometricLine_residues {k : Type} [Field k] [Fintype k] (U : Submodule (Alg k) (Vec (Alg k) 4))
    (rank : finrank (Alg k) U = 2) : CardBound
      {a : Vec k 3 | Fin.snoc (algebraMap k (Alg k) ∘ a) 1 ∈ U} (Fintype.card k) := by
  let ι := algebraMap k (Alg k)
  let S := {a : Vec k 3 | Fin.snoc (ι ∘ a) 1 ∈ U}
  obtain ⟨i,sep⟩ := affineLine_injectiveCoordinate U rank
  let coord (a : Vec k 3) := Fin.snoc (α := fun _ ↦ k) a 1 i
  have base (a) : ι (coord a) = Fin.snoc (α := fun _ ↦ Alg k) (ι ∘ a) 1 i := by
    dsimp only [coord]; cases i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,map_one,Function.comp_apply]
  have inj : Set.InjOn coord S := by
    intro a ha b hb same
    have eq := sep ha hb ((base a).symm.trans ((congrArg ι same).trans (base b)))
    exact funext fun j ↦ ι.injective (congrFun eq j)
  have card := Set.ncard_le_ncard_of_injOn coord (s := S) (t := Set.univ)
    (fun _ _ ↦ Set.mem_univ _) inj (Set.finite_univ)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at card
  exact ⟨Set.toFinite _,Nat.cast_le.mpr card⟩

/-- The residue classes failing the ordinary Taylor test lie on one of
the D geometric lines given by the reduction certificate. -/
theorem exceptionalCubic_residues {k : Type} [Field k] [Fintype k] (h : Poly k 3)
    (deg : h.totalDegree = 3) {D : ℝ} (lines : CardBound (surfaceLines (geometric (affineCubicClosure h 1 0))) D) :
    CardBound {a : Vec k 3 | ∃ v : Vec (Alg k) 3, v ≠ 0 ∧ ∀ t : Alg k,
      eval (t • v+algebraMap k (Alg k) ∘ a) (geometric h) = 0} (D*Fintype.card k) := by
  let ι := algebraMap k (Alg k)
  have dh : (geometric h).totalDegree = 3 := by
    change (map ι h).totalDegree = 3
    simpa only [totalDegree,support_map_of_injective h ι.injective] using deg
  have closure : affineCubicClosure (geometric h) 1 0 = geometric (affineCubicClosure h 1 0) := by
    change _ = map ι _
    rw [← integralCubicClosure_field,← integralCubicClosure_field,integralCubicClosure_map]
    rfl
  apply cardBound_of_set_cover lines _ (fun U ↦ {a : Vec k 3 | Fin.snoc (ι ∘ a) 1 ∈ U.val}) _ (Nat.cast_nonneg _)
    (fun U ↦ geometricLine_residues U.val U.property.1)
  rintro a ⟨v,nv,on⟩
  obtain ⟨U,hU,atCentre⟩ := affineLine_projectiveClosure dh (ι ∘ a) v nv on
  exact ⟨⟨U,closure ▸ hU⟩,atCentre⟩

/-- A fixed-degree grid estimate suffices for the total number of
surface residues. It applies at all characteristics. -/
theorem cubicSurface_residues {k : Type} [Field k] [Fintype k] (h : Poly k 3) (deg : h.totalDegree = 3) :
    CardBound {a : Vec k 3 | eval a h = 0} (9*(Fintype.card k:ℝ)^2) := by
  have nz : h ≠ 0 := fun eq ↦ by simp [eq] at deg
  let G : Fin 3 → Finset k := fun _ ↦ Finset.univ
  have cap := hypersurfaceGrid_card h nz G
  have all : gridSet G = Set.univ := Set.eq_univ_of_forall fun a i ↦ Finset.mem_univ _
  rw [all,Set.inter_univ] at cap
  have bound : (∑ i, h.degreeOf i * ∏ j ∈ Finset.univ.erase i, (G j).card) ≤ 9*(Fintype.card k)^2 := calc
    _ ≤ ∑ i : Fin 3, 3 * ∏ j ∈ Finset.univ.erase i, (G j).card := Finset.sum_le_sum
      fun i _ ↦ Nat.mul_le_mul_right _ ((degreeOf_le_totalDegree h i).trans deg.le)
    _ = _ := by simp [G]; ring
  exact ⟨Set.toFinite _,by exact_mod_cast cap.trans bound⟩

end DimensionGrowth
