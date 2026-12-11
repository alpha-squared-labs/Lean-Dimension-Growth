/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantNoncyclicGeometry
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedTrace
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension

/-! Dimension bounds for matrix incidences with a linear image.
Differences of points in a fixed fibre lie in a specified subspace. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m d e : ℕ}

theorem determinantAffineDifference_dimension [Infinite k] (S : Set (Vec k n)) (W : Submodule k (Vec k n))
    (cap : finrank k W≤d) (differences : ∀ x∈S, ∀ y∈S, x-y∈W) : dimAtMost S d := by
  rcases S.eq_empty_or_nonempty with empty|⟨u,hu⟩
  · exact Or.inl empty
  let P (i : Fin n) : Poly k (n+0) := X (i.castAdd 0)+C (u i)
  have subset : S⊆parametrizedImage (W : Set (Vec k n)) P := by
    intro x hx
    exact ⟨x-u,differences x hx u hu,Fin.elim0,funext fun i ↦ by simp [P]⟩
  apply dimAtMost_of_affineDim_le
  apply (affineDim_mono subset).trans ((parametrizedImage_dimension _ P).trans ?_)
  rw [subspace_affineDim,Nat.cast_zero,add_zero]
  exact_mod_cast cap

theorem determinantLinearFibre_dimension [IsAlgClosed k] (S : Set (Vec k n))
    (complex : ∃ b,complexity S b) (L : Vec k n →ₗ[k] Vec k m) (T : Set (Vec k m))
    (base : dimAtMost T d) (inc : ∀ x∈S, L x∈T)
    (fibres : ∀ y : Vec k m, dimAtMost {x | x∈S ∧ L x=y} e) : dimAtMost S (d+e : ℕ) := by
  let F (i : Fin m) := functionalPolynomial ((LinearMap.proj i).comp L)
  have evalF (x : Vec k n) (i) : eval x (F i)=L x i := eval_functionalPolynomial _ x
  have fiber (y : Vec k m) : dimAtMost {x | x∈S ∧ ∀ i, eval x (F i)=y i} e := by
    apply dimAtMost_subset _ (fibres y)
    rintro x ⟨hx,values⟩
    exact ⟨hx,funext fun i ↦ (evalF x i).symm.trans (values i)⟩
  have image : (fun x i ↦ eval x (F i)) '' S⊆T := by
    rintro _ ⟨x,hx,rfl⟩
    change (fun i ↦ eval x (F i))∈T
    rw [funext (evalF x)]
    exact inc x hx
  apply dimAtMost_of_affineDim_le
  apply (constructible_fibre_dimension S complex F fiber).trans
  rw [Nat.cast_add]
  exact add_le_add ((affineDim_mono image).trans (affineDim_le_of_dimAtMost base)) le_rfl

/-- The two linear annihilation conditions may involve different
matrices. A solution factors through coker B with values in ker A. -/
theorem determinantMixedAnnihilator_finrank (A B : Mat k n) :
    finrank k (matrixLeftAnnihilator A ⊓ matrixRightAnnihilator B : Submodule k (Mat k n))=
      (n-B.rank)*(n-A.rank) := by
  let V := Vec k n
  let f := A.mulVecLin
  let g := B.mulVecLin
  let L : ((V ⧸ g.range) →ₗ[k] f.ker) →ₗ[k] (V →ₗ[k] V) := {
    toFun := fun h ↦ (f.ker.subtype.comp h).comp g.range.mkQ
    map_add' := by intro h r; ext x; rfl
    map_smul' := by intro t h; ext x; rfl }
  let J := LinearMap.toMatrix'.toLinearMap.comp L
  have applyJ (h) : (J h).mulVecLin=L h := LinearMap.mulVecLin_toMatrix' _
  have inject : Function.Injective J := by
    intro h r eq
    have same : L h=L r := by rw [←applyJ,←applyJ,eq]
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    obtain ⟨x,rfl⟩ := g.range.mkQ_surjective y
    exact DFunLike.congr_fun same x
  have vanish {M T : Mat k n} (zero : M*T=0) : M.mulVecLin.comp T.mulVecLin=0 := by
    rw [←mulVecLin_mul,zero,mulVecLin_zero]
  have ran : J.range=matrixLeftAnnihilator A ⊓ matrixRightAnnihilator B := by
    ext M
    constructor
    · rintro ⟨h,rfl⟩
      refine ⟨(mem_matrixLeftAnnihilator _ _).mpr ?_,(mem_matrixRightAnnihilator _ _).mpr ?_⟩
      · apply Matrix.toLin'.injective
        change (A*J h).mulVecLin=(0 : Mat k n).mulVecLin
        rw [mulVecLin_mul,mulVecLin_zero,applyJ]
        exact LinearMap.ext fun x ↦ (h (g.range.mkQ x)).property
      · apply Matrix.toLin'.injective
        change (J h*B).mulVecLin=(0 : Mat k n).mulVecLin
        rw [mulVecLin_mul,mulVecLin_zero,applyJ]
        apply LinearMap.ext
        intro x
        change (h (g.range.mkQ (g x))).val=0
        rw [show g.range.mkQ (g x)=0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩,map_zero]
        rfl
    · rintro ⟨left,right⟩
      let h := M.mulVecLin.codRestrict f.ker
        (fun x ↦ DFunLike.congr_fun (vanish ((mem_matrixLeftAnnihilator _ _).mp left)) x)
      have kills : g.range≤h.ker := by
        rintro _ ⟨x,rfl⟩
        exact Subtype.ext (DFunLike.congr_fun (vanish ((mem_matrixRightAnnihilator _ _).mp right)) x)
      refine ⟨g.range.liftQ h kills,?_⟩
      apply Matrix.toLin'.injective
      change (J _).mulVecLin=M.mulVecLin
      rw [applyJ]
      exact LinearMap.ext fun _ ↦ rfl
  have dim := LinearMap.finrank_range_of_inj inject
  rw [ran,Module.finrank_linearMap] at dim
  have kr := f.finrank_range_add_finrank_ker
  have qr := g.range.finrank_quotient_add_finrank
  have rf : finrank k f.range=A.rank := A.finrank_range_mulVecLin
  have rg : finrank k g.range=B.rank := B.finrank_range_mulVecLin
  have nv : finrank k V=n := finrank_fin_fun k
  change finrank k f.range+finrank k f.ker=finrank k V at kr
  change finrank k (V ⧸ g.range)+finrank k g.range=finrank k V at qr
  simpa only [show finrank k f.ker=n-A.rank by omega,show finrank k (V ⧸ g.range)=n-B.rank by omega] using dim

end DimensionGrowth
