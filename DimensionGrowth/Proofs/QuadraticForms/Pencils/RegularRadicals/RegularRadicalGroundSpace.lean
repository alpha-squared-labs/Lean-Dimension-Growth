/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalPencilRankTests
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGroundSpace
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import Mathlib.Algebra.MvPolynomial.Funext

/-! The unique codimension-two tangent space of a full-effective cubic regular modulo the common
radical descends over a perfect field of odd characteristic, including the ground residue fields
of the count for pencils regular modulo the common radical. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {m : ℕ}

/-- The output along a nonzero common radical vector survives over every
infinite field when all effective variables are present. -/
theorem commonRadical_output [Infinite k] {n : ℕ} (P : Pencil k m) {F : Poly k n}
    (model : P.hasModel F) (eff : effective F=m+2) :
    ∀ w∈P.commonRadical,w≠0 → (∑ i,w i • P.b i)≠0 := by
  exact P.commonRadical_output_ne_zero_of_translations (fun {v} stable ↦ by
    change polar F v=0
    apply MvPolynomial.funext
    intro x
    obtain ⟨f,values,slope⟩ := affineLine_polar_evaluation F x v
    have constant : f=Polynomial.C (eval x F) := Polynomial.funext fun a ↦
      (values a).trans ((stable x a).trans Polynomial.eval_C.symm)
    simpa [constant] using (slope 0).symm) eff model

/-- The tangent subspace in the given coordinates of the essential quotient. -/
theorem containedSpace [Infinite k] [NeZero (2:k)] (hm : 5≤m) (F : Poly k (m+2)) (P : Pencil k m)
    (model : P.hasModel F) (minimum : P.minRank 3) (reg : P.regularModRadical) (eff : effective F=m+2) :
    ∃ S : Submodule k (Vec k (m+2)),finrank k S=m ∧ (∀ x∈S,eval x F=0) ∧
      ∀ U : Submodule k (Vec k (m+2)),m≤finrank k U → (∀ x∈U,eval x F=0) → U=S := by
  obtain ⟨R,sur,value⟩ := model
  have dims : finrank k (Vec k (m+2))=finrank k (Vec k m × Vec k 2) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective R ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  let N := (LinearMap.snd k (Vec k m) (Vec k 2)).comp R
  have rank := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Prod.snd_surjective.comp sur),finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  refine ⟨N.ker,by omega,?_,?_⟩
  · intro x hx
    have zero {g : Poly k 2} {a : ℕ} (hom : g.IsHomogeneous (a+1)) : eval (0 : Vec k 2) g=0 := by
      simpa using hom.eval_smul (0:k) (0:Vec k 2)
    rw [value]
    dsimp only
    rw [show (R x).2=0 from hx]
    simp only [zero P.cubic,fun i ↦ zero (P.bquad i)]
    simp [Pencil.matrix,quad,dot]
  intro U large van
  have output := commonRadical_output P ⟨R,sur,value⟩ eff
  have eq := P.regularModRadical_space_unique hm minimum reg output (U.map e.toLinearMap) (large.trans_eq (e.finrank_map_eq U).symm)
    (by rintro _ ⟨x,hx,rfl⟩; exact (value x).symm.trans (van x hx))
  have sub : U≤N.ker := fun x hx ↦ show e x∈(LinearMap.snd k (Vec k m) (Vec k 2)).ker from eq ▸ ⟨x,hx,rfl⟩
  exact Submodule.eq_of_le_of_finrank_le sub (by omega)

theorem groundSpace [IsGalois k (Alg k)] [NeZero (2:k)] (hm : 5≤m) (F : Poly k (m+2)) (P : Pencil (Alg k) m)
    (model : P.hasModel (geometric F)) (minimum : P.minRank 3) (reg : P.regularModRadical) (eff : effective F=m+2) :
    ∃ S : Submodule k (Vec k (m+2)),finrank k S=m ∧ (∀ x∈baseSpace S,eval x (geometric F)=0) ∧
      ∀ U : Submodule (Alg k) (Vec (Alg k) (m+2)),m≤finrank (Alg k) U → (∀ x∈U,eval x (geometric F)=0) → U=baseSpace S := by
  let ι := algebraMap k (Alg k)
  have : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  obtain ⟨T,dim,van,unique⟩ := containedSpace hm (geometric F) P model minimum reg ((effective_baseChange F).trans eff)
  have desc : baseSpace (planeFieldPoints k T)=T := by
    apply baseSpace_of_galoisStable; intro σ
    apply congrArg SetLike.coe (unique (geometricPlaneAction (m+2) σ T) (by rw [geometricPlaneAction_finrank,dim]) ?_)
    rintro _ ⟨x,hx,rfl⟩
    change eval (extendVec σ.toRingHom x) (geometric F)=0
    rw [geometricAut_eval,van x hx,map_zero]
  exact ⟨_,by rw [←baseSpace_finrank,desc,dim],by simpa only [desc] using van,fun U hi on ↦ (unique U hi on).trans desc.symm⟩

end DimensionGrowth.RegularRadical
