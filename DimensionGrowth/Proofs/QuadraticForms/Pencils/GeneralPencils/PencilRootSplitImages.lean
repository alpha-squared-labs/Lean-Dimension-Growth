/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootPolarRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolarCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitTraceWitness

/-! On the kernel of the normal square coefficient, a difference outside
the common radical has two distinct linear factors. Their intersection
has codimension two and differs from the unique contained space S.
This gives a nonzero boundary for divisibility in the original box. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
namespace PencilRootCoordinates

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {S : Submodule k (Vec k n)}
    (P : PencilRootCoordinates S) {F : Poly k n}

theorem rootPolar_splitTrace (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0)
    (unique : ∀ W : Submodule k (Vec k n), n≤finrank k W+2 → (∀ x∈W, eval x F=0) → W=S)
    {h : Vec k n} (mem : h∈P.firstRadical F) (outside : h∉pencilTangentRadical F S)
    (zero : P.squareCoefficient F h=0) :
    let l := P.residualNormal F h
    let H := (dotProductEquiv k _ P.a).ker
    let W := (dotProductEquiv k _ l).ker
    l≠0 ∧ H≠W ∧ 2≤effective (polar F h) ∧ ∃ x∈H ⊓ W, eval x F≠0 := by
  intro l H W
  obtain ⟨z,zs,nz⟩ : ∃ z∈S, l ⬝ᵥ z≠0 := by
    by_contra! all
    exact outside ((P.residualNormal_vanish_iff hom van mem).mp all)
  have nl : l≠0 := fun eq ↦ nz (by rw [eq,zero_dotProduct])
  have zh : z∈H := ((P.mem_tangent z).mp zs).1
  have zw : z∉W := nz
  have proper : H ⊓ W < H := lt_of_le_of_ne inf_le_left fun eq ↦ zw ((eq.symm ▸ zh : z∈H ⊓ W).2)
  have hdim (a : Vec k n) (a0 : a≠0) : finrank k (dotProductEquiv k _ a).ker+1=n := by
    simpa only [finrank_fin_fun] using (dotProductEquiv k _ a).finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv k _).map_ne_zero_iff.mpr a0)
  have hd : finrank k H+1=n := hdim P.a P.normal_ne
  have wd : finrank k W+1=n := hdim l nl
  have upper := Submodule.finrank_lt_finrank_of_lt proper
  change finrank k (H ⊓ W : Submodule k (Vec k n))<finrank k H at upper
  have sum := Submodule.finrank_sup_add_finrank_inf_eq H W
  change finrank k (H ⊔ W : Submodule k (Vec k n))+finrank k (H ⊓ W : Submodule k (Vec k n))=
    finrank k H+finrank k W at sum
  have ambient := (H ⊔ W : Submodule k (Vec k n)).finrank_le.trans_eq (finrank_fin_fun k)
  change finrank k (H ⊔ W : Submodule k (Vec k n))≤n at ambient
  have dim : finrank k (H ⊓ W : Submodule k (Vec k n))+2=n := by omega
  refine ⟨nl,fun eq ↦ zw (eq ▸ zh),?_,?_⟩
  · let Q := polar F h
    let M := quadricHessian k n Q
    have quad := cubicPolar_homogeneous hom h
    have ker : M.mulVecLin.ker≤H ⊓ W := fun _ hx ↦
      splitQuadric_kernelInFactors quad P.normal_ne nl (P.rootPolar_splitRank hom van mem zero).1 hx
    have rank := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at rank
    change M.rank+finrank k M.mulVecLin.ker=n at rank
    have bound := Submodule.finrank_mono ker
    change finrank k M.mulVecLin.ker≤finrank k (H ⊓ W : Submodule k (Vec k n)) at bound
    have eff : M.rank=effective (polar F h) := quadricHessian_rank_effective quad
    omega
  · by_contra! all
    exact zw ((unique _ dim.ge all).symm ▸ zs : z∈H ⊓ W).2

end PencilRootCoordinates

/-- Both parts of the split polar are counted with the height of the
short span in the kernel of the square coefficient. The height of each
factor normal is controlled by the actual integral displacement. -/
theorem pencilRoot_splitImage (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0<n) (D η : ℝ) (one : 1≤D) (pos : 0<η) :
    ∃ c>(0:ℝ), ∀ (F : Poly K n) (S : Submodule K (Vec K n)) (P : PencilRootCoordinates S)
      (B : ℝ) (h : Vec K n), F.IsHomogeneous 3 → 2≤B → coeffHeight F≤D*B^D →
      (∀ x∈S, eval x F=0) →
      (∀ W : Submodule K (Vec K n), n≤finrank K W+2 → (∀ x∈W, eval x F=0) → W=S) →
      let V := P.secondRadical F ⊓ (P.squareCoefficient F).ker
      let R := (2:ℝ)^finrank ℚ K
      let U := integralBoxSpan V (R*B)
      h∈V → h∉pencilTangentRadical F S → h∉vertex F → h∈integralBox K n (R*B) →
      CardBound (U.mkQ '' {x∈zeroBox F B | eval x (polar F h)=0})
        (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨c,hc,count⟩ := smallRadical_splitPolarProperImage lattice flag K n hn D η one pos
  refine ⟨c,hc,?_⟩
  intro F S P B h hom big coeff van unique V R U hv outside nv short
  obtain ⟨nl,distinct,high,proper⟩ := P.rootPolar_splitTrace hom van unique hv.1.1 outside hv.2
  have split := P.rootPolar_splitRank hom van hv.1.1 hv.2
  apply count F V h P.a (P.residualNormal F h) B hom big coeff
    (fun _ hx ↦ P.secondRadical_singular hom van hx.1) hv short nv split.1 P.normal_ne nl _ distinct proper
  exact fun z hz ↦ (P.rootPolar_splitRank hom van hz.1.1 hz.2).2.trans high

end DimensionGrowth
