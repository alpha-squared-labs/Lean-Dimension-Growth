/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPullbackCoefficientRoots
import all DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightIrreducibleCurvePurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CharpolyRealTraces

/-! Pure radii propagate from a rational marked point by smooth affine
curves through pairs of closed points which preserve a finite étale cover. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

/-- For one prescribed connected finite étale cover and marked point,
test each closed point by a smooth affine curve through both points on
which the cover stays connected. The ground extension may vary. -/
@[expose] def HasConnectedMonodromyTestCurves (s : closedPoints X) (Y : FiniteEtaleOver X) : Prop :=
  ∀ v : closedPoints X, ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra k L)
    (C : Scheme.{0}) (_ : IsAffine C) (_ : IsNoetherian C) (_ : ConnectedSpace C) (c : C ⟶ Spec (.of L))
    (_ : LocallyOfFiniteType c) (_ : QuasiCompact c) (_ : IsSeparated c) (_ : SmoothOfRelativeDimension 1 c)
    (_ : ConnectedSpace ↥(Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap L (Alg L))))))
    (g : C ⟶ X) (_ : LocallyOfFiniteType g), g ≫ f = c ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) ∧
      ConnectedSpace ((finiteEtaleBaseChange g).obj Y).left ∧
      ∃ a b : closedPoints C, g.base a.val = s.val ∧ g.base b.val = v.val

variable [ConnectedSpace X] [LocallyOfFiniteType f] (x : GeometricPoint X)
local notation "Fr" v:arg => geometricFrobeniusFamily (f) x (v)
local notation "pull" g:arg y:arg P:arg => (etaleFundamentalGroupMulEquiv (P)).toMonoidHom.comp
  (etaleFundamentalGroupMap (g) (y)).toMonoidHom

/-- A coefficient representation which has real Frobenius polynomials
at every closed point retains them on every arithmetic test curve. -/
theorem realCoefficientPolynomial_pullback {E : Type} [Field E] {r : ℕ}
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E) (θ : E →+* ℂ)
    (real : ∀ v : closedPoints X, ∀ m, θ ((ρ (Fr v)).val.charpoly.coeff m) ∈ Set.range ((↑) : ℝ → ℂ))
    {L : Type} [Field L] [Fintype L] {C : Scheme.{0}} [ConnectedSpace C] (c : C ⟶ Spec (.of L))
    [LocallyOfFiniteType c] (g : C ⟶ X) [LocallyOfFiniteType g] (y : GeometricPoint C)
    (P : finiteEtaleFiberFunctor (y.map g) ≅ finiteEtaleFiberFunctor x) (u : closedPoints C) (m : ℕ) :
    θ (((ρ.comp (pull g y P)) (geometricFrobeniusFamily c y u)).val.charpoly.coeff m) ∈ Set.range ((↑) : ℝ → ℂ) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  let v : closedPoints X := ⟨_,g.closedPoints_subset_preimage_closedPoints u.property⟩
  rw [coefficientCharpoly_pullback_pow f c g x y P ρ u v.property,←Matrix.charpoly_mulVecLin,Matrix.mulVecLin_pow]
  apply coeff_charpoly_map_mem_range_ofReal_of_trace_pow
  intro n _
  rw [←pow_mul]
  exact map_trace_pow_mem_range_ofReal_of_coeff θ (ρ (Fr v)).val.mulVecLin
    (by simpa only [Matrix.charpoly_mulVecLin] using real v) _



/-- A closed mark determines the common radius of each absolutely
irreducible arithmetic block. Its Frobenius norm is normalized by the
positive residue degree of that mark. -/
theorem irreducibleCoefficientBlocks_globalRadii_of_closedMark {ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ ≠ ringChar k)
    {E D : Type} [Field E] [Algebra ℚ_[ℓ] E] [NontriviallyNormedField D] [CompleteSpace D]
    [IsAlgClosed D] [NormedAlgebra ℚ_[ℓ] D] [Algebra E D] [IsScalarTower ℚ_[ℓ] E D]
    {l : ℕ} (basis : Module.Basis (Fin l) ℚ_[ℓ] E) {J : Type} [Fintype J] (r : J → ℕ)
    (σ : (t : J) → EtaleFundamentalGroup X x →* GL (Fin (r t)) E)
    (ct : ∀ t, Continuous (restrictScalarsRep basis (σ t))) (pos : ∀ t, 0 < r t)
    (irr : ∀ t, IsIrreducibleAfterScalarExtension D (σ t))
    {m : ℕ} (τ : EtaleFundamentalGroup X x →* GL (Fin m) E) (cτ : Continuous (restrictScalarsRep basis τ))
    (θ : E →+* ℂ) (real : ∀ v : closedPoints X, ∀ a : ℕ,
      θ (((∏ t, (σ t (Fr v)).val.charpoly) * (τ (Fr v)).val.charpoly).coeff a) ∈ Set.range ((↑) : ℝ → ℂ))
    (s : closedPoints X)
    (curves : ∀ Y : FiniteEtaleOver X, ConnectedSpace Y.left → HasConnectedMonodromyTestCurves f s Y) :
    ∀ t, ∃ β : ℝ, 0 < β ∧ ∀ (v : closedPoints X) (z : ℂ),
      ((σ t (Fr v)).val.charpoly.map θ).IsRoot z → ‖z‖ = β ^ residueDegree f v.val := by
  classical
  obtain ⟨Y,conn,detect⟩ := exists_cover_preserving_coefficientBlocks x basis r σ ct irr
  obtain ⟨R,ξ,cξ,pol⟩ := remainingBlockRepresentation basis r σ ct τ cτ Finset.univ
  have realξ (v : closedPoints X) (a : ℕ) : θ ((ξ (Fr v)).val.charpoly.coeff a) ∈ Set.range ((↑) : ℝ → ℂ) := by
    rw [pol]
    exact real v a
  intro t
  let M := (σ t (Fr s)).val
  obtain ⟨z₀,h₀⟩ := (IsAlgClosed.splits (M.charpoly.map θ)).exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne
    (n:=0) (by simpa only [Polynomial.natDegree_map,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using (pos t).ne'))
  let β := ‖z₀‖ ^ ((residueDegree f s.val : ℝ)⁻¹)
  have nonneg : 0 ≤ β := Real.rpow_nonneg (norm_nonneg _) _
  have mark : β ^ residueDegree f s.val = ‖z₀‖ := by
    change (‖z₀‖ ^ ((residueDegree f s.val : ℝ)⁻¹)) ^ _ = _
    rw [← Real.rpow_mul_natCast (norm_nonneg _),inv_mul_cancel₀,Real.rpow_one]
    exact_mod_cast (residueDegree_pos f s.val s.property).ne'
  have compare (v : closedPoints X) (z : ℂ) (hz : ((σ t (Fr v)).val.charpoly.map θ).IsRoot z) :
      0 < β ∧ ‖z‖ = β ^ residueDegree f v.val := by
    obtain ⟨L,_,_,_,C,_,_,_,c,_,_,_,_,_,g,_,_,connected,a,b,ha,hb⟩ := curves Y conn v
    let y := geometricPointAt C a.val
    let P := (nonempty_finiteEtaleFiberFunctorIso X (y.map g) x).some
    let φ := pull g y P
    have mapC : Continuous φ := (continuous_etaleFundamentalGroupMulEquiv P).comp (etaleFundamentalGroupMap g y).continuous
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
    have closed (u : closedPoints C) := g.closedPoints_subset_preimage_closedPoints u.property
    have ia := detect g y P connected
    have ctσ (j : J) : Continuous (restrictScalarsRep basis ((σ j).comp φ)) := (ct j).comp mapC
    have ctτ : Continuous (restrictScalarsRep basis (τ.comp φ)) := cτ.comp mapC
    have hp : ℓ ≠ ringChar L := (Algebra.ringChar_eq k L) ▸ odd
    obtain ⟨γ,hγ,pure⟩ := irreducibleCoefficientBlocks_curvePurity c y hp basis r
      (fun j ↦ (σ j).comp φ) ctσ ia (τ.comp φ) ctτ θ (fun u j ↦ by
        have h := realCoefficientPolynomial_pullback f x ξ θ realξ c g y P u j
        change θ ((ξ (φ (geometricFrobeniusFamily c y u))).val.charpoly.coeff j) ∈ _ at h
        rw [pol] at h
        exact h) t
    have rad (u : closedPoints C) (w : ℂ) (root : ((σ t (Fr ⟨_,closed u⟩)).val.charpoly.map θ).IsRoot w) :
        ‖w‖ ^ residueFieldMapDegree g u = γ ^ residueDegree c u.val := by
      rw [←norm_pow]
      exact pure u _ (coefficientRoot_pullback_pow f c g x y P (σ t) θ u (closed u) w root)
    have im₀ : (⟨_,closed a⟩ : closedPoints X) = s := Subtype.ext ha
    have im : (⟨_,closed b⟩ : closedPoints X) = v := Subtype.ext hb
    have n₀ := rad a z₀ (im₀ ▸ h₀)
    have nz := rad b z (im ▸ hz)
    have da := residueDegree_pullback_mul f c g a (closed a)
    have db := residueDegree_pullback_mul f c g b (closed b)
    rw [ha] at da
    rw [hb] at db
    have powers : γ = β ^ Module.finrank k L :=
      (pow_left_inj₀ hγ.le (pow_nonneg nonneg _) (residueDegree_pos c a.val a.property).ne').mp
        (n₀.symm.trans (by rw [← mark,←pow_mul,←pow_mul,da]))
    have : Finite (C.residueField b.val) := finite_residueField c b.val b.property
    refine ⟨lt_of_le_of_ne nonneg (fun eq ↦ ?_),?_⟩
    · have hlt := hγ
      rw [powers,←eq,zero_pow (Module.finrank_pos (R:=k) (M:=L)).ne'] at hlt
      exact lt_irrefl _ hlt
    · apply (pow_left_inj₀ (norm_nonneg _) (pow_nonneg nonneg _) (residueFieldMapDegree_ne_zero g b)).mp
      rw [nz,powers,←pow_mul,←pow_mul,db]
  exact ⟨β,(compare s z₀ h₀).1,fun v z hz ↦ (compare v z hz).2⟩

set_option linter.unusedVariables false in
/-- The rational-mark specialization of the closed-mark propagation theorem. -/
theorem irreducibleCoefficientBlocks_globalRadii {ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ ≠ ringChar k)
    {E D : Type} [Field E] [Algebra ℚ_[ℓ] E] [NontriviallyNormedField D] [CompleteSpace D]
    [IsAlgClosed D] [NormedAlgebra ℚ_[ℓ] D] [Algebra E D] [IsScalarTower ℚ_[ℓ] E D]
    {l : ℕ} (basis : Module.Basis (Fin l) ℚ_[ℓ] E) {J : Type} [Fintype J] (r : J → ℕ)
    (σ : (t : J) → EtaleFundamentalGroup X x →* GL (Fin (r t)) E)
    (ct : ∀ t, Continuous (restrictScalarsRep basis (σ t))) (pos : ∀ t, 0 < r t)
    (irr : ∀ t, IsIrreducibleAfterScalarExtension D (σ t))
    {m : ℕ} (τ : EtaleFundamentalGroup X x →* GL (Fin m) E) (cτ : Continuous (restrictScalarsRep basis τ))
    (θ : E →+* ℂ) (real : ∀ v : closedPoints X, ∀ a : ℕ,
      θ (((∏ t, (σ t (Fr v)).val.charpoly) * (τ (Fr v)).val.charpoly).coeff a) ∈ Set.range ((↑) : ℝ → ℂ))
    (s : closedPoints X) (one : residueDegree f s.val = 1)
    (curves : ∀ Y : FiniteEtaleOver X, ConnectedSpace Y.left → HasConnectedMonodromyTestCurves f s Y) :
    ∀ t, ∃ β : ℝ, 0 < β ∧ ∀ (v : closedPoints X) (z : ℂ),
      ((σ t (Fr v)).val.charpoly.map θ).IsRoot z → ‖z‖ = β ^ residueDegree f v.val :=
  irreducibleCoefficientBlocks_globalRadii_of_closedMark f x odd basis r σ ct pos irr τ cτ θ real s curves

end DimensionGrowth
