/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilParallelRayOdd
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleCurveRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreStationary
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres

/-! For a parallel displacement the shifted tangent gradient lies in
the ray frequency space. The same is then true of the original tangent
frequency. The displacement direction supplies one further equation. -/
public noncomputable section
open Matrix Module MvPolynomial Finset Submodule
open scoped Classical
namespace DimensionGrowth
open MovingRadical MaskedRay Pencil

private theorem parallelRaySpace {k : Type} [Field k] {m : ℕ} (q : Vec k 2) (W : Submodule k (Vec k m)) :
    ∃ Z : Submodule k (Vec k ((m+2)+(m+2))),finrank k Z≤m+1+finrank k W+2 ∧
      ∀ (h w : Vec k (m+2)) (c : k),back h=c • q → front (n:=2) w∈W → Fin.append h w∈Z := by
  let e := splitEndpointCoordinates k m 2
  let f := splitEndpointCoordinates k (m+2) (m+2)
  let H := e.symm.toLinearMap.comp ((LinearMap.id (R:=k) (M:=Vec k m)).prodMap ((LinearMap.id (R:=k) (M:=k)).smulRight q))
  let L := e.symm.toLinearMap.comp (W.subtype.prodMap (LinearMap.id (R:=k) (M:=Vec k 2)))
  let J := f.symm.toLinearMap.comp (H.prodMap L)
  have j := J.finrank_range_le
  rw [finrank_prod,finrank_prod,finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_self] at j
  refine ⟨J.range,by omega,?_⟩
  intro h w c ray member
  refine ⟨((front (n:=2) h,c),(⟨front (n:=2) w,member⟩,back (m:=m) w)),?_⟩
  change Fin.append (Fin.append (front (n:=2) h) (c • q)) (Fin.append (front (n:=2) w) (back (m:=m) w))=Fin.append h w
  rw [←ray,show Fin.append (front (n:=2) h) (back (m:=m) h)=h from Fin.append_castAdd_natAdd,
    show Fin.append (front (n:=2) w) (back (m:=m) w)=w from Fin.append_castAdd_natAdd]

theorem pencil_parallelRay_rows (m : ℕ) (wide : 7≤m) : ∃ B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k m) (F : Poly k (m+2)),
    F.IsHomogeneous 3 → (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (M : EndpointOpen k) (γ : Point k 2),3≤(P.matrix γ.rep).rank →
    (radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 ∨ 5≤(P.matrix γ.rep).rank) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=m+2) (fun z ↦
      if γ.rep 0*(back (m:=m) (n:=2) (front z)) 1-γ.rep 1*(back (m:=m) (n:=2) (front z)) 0=0 then
        deletedOneRay ψ F M γ (front z) (back z) else 0) 11 B := by
  let n := m+2
  let b := (n+n)+((n+n)+1)+1
  refine ⟨n+n+Fintype.card Bool*(n+n+max (n+n+1) b)+Fintype.card Bool,?_⟩
  intro k _ _ _ _ P F hom model M γ three high ψ nt
  let q := γ.rep
  let A := P.matrix q
  let W := rayFrequencySpace P q
  let r := A.rank
  let e := finrank k W
  let j := m+1-e
  have em : e≤m := W.finrank_le.trans_eq (finrank_fin_fun k)
  obtain ⟨Z,dim,mem⟩ := parallelRaySpace q W
  let S := baseSpace Z
  have cod : codimAtLeast (S : Set (Vec (Alg k) (n+n))) j := Or.inr ⟨by dsimp [n,j];omega,by
    rw [subspace_affineDim,show finrank (Alg k) S=finrank k Z from baseSpace_finrank Z]
    change finrank k Z≤m+1+e+2 at dim
    exact_mod_cast (show finrank k Z≤n+n-j by dsimp [n,j];omega)⟩
  let par (h : Vec k n) := q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0=0
  let G (z : Vec k (n+n)) := if par (front z) then deletedOneRay ψ F M γ (front z) (back z) else 0
  have align (h : Vec k n) (yes : par h) : ∃ c : k,back (m:=m) (n:=2) h=c • q := by
    by_cases dead : back (m:=m) (n:=2) h=0
    · exact ⟨0,by rw [dead,zero_smul]⟩
    obtain ⟨c,_,eq⟩ := Pencil.binaryProportional γ.rep_ne_zero dead yes
    exact ⟨c,eq⟩
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k) (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  have support (z) (live : G z≠0) : geomGrid (S : Set _) z := by
    let h := front (m:=n) (n:=n) z
    let w := back (m:=n) (n:=n) z
    have yes : par h := by by_contra no;exact live (ite_eq_right no)
    obtain ⟨c,ray⟩ := align h yes
    have raw : deletedOneRay ψ F M γ h w≠0 := by rwa [show G z=_ from ite_eq_left yes] at live
    obtain ⟨u,nz⟩ : ∃ u : k,fixedDeletedRay ψ F M q h w u≠0 := by
      by_contra! none
      apply raw
      rw [deletedOneRay_eq_fixed ψ F hom M γ h w]
      change ∀ u,fixedDeletedRay ψ F M γ.rep h w u=0 at none
      simp [none]
    have bmem : (fun i ↦ eval q (P.b i))∈W := mem_sup_right (mem_span_singleton_self _)
    have grad : front (m:=m) (n:=2) (gradientAt F h)∈W := by
      rw [Pencil.ZeroCentre.tangentGradient P hom model h,ray,P.matrix_smul,smul_mulVec,
        show (fun i ↦ eval (c • q) (P.b i))=c^2 • (fun i ↦ eval q (P.b i)) from funext (fun i ↦ (P.bquad i).eval_smul c q)]
      exact W.add_mem (W.smul_mem _ (W.smul_mem _ (mem_sup_left (show A *ᵥ (front (n:=2) h)∈A.mulVecLin.range from ⟨_,rfl⟩)))) (W.smul_mem _ bmem)
    have lin := fixedDeletedRay_frequency M ψ nt odd F P model q h w u nz
    have v : front (n:=2) w∈W := by simpa using W.sub_mem lin (W.smul_mem u grad)
    have grid : z∈Z := (show Fin.append h w=z from Fin.append_castAdd_natAdd) ▸ mem h w c ray v
    exact Submodule.subset_span ⟨z,grid,rfl⟩
  let Q := residueSize k
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have finish (β : ℝ) (cost : 6*β-j≤5*(m:ℝ)-6) (est : ∀ (h w : Vec k n),par h →
      ‖deletedOneRay ψ F M γ h w‖≤11*Q^β) := by
    apply supportedFifthRows m b j wide β 11 (by norm_num) cost (by dsimp [j];omega) S
      (quadricZeroCentre_linearSpace_complexity S) cod G _ support
    intro z
    by_cases hp : par (front z)
    · exact (show G z=_ from ite_eq_left hp) ▸ est _ _ hp
    · rw [show G z=0 from ite_eq_right hp,norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg qp.le _)
  have count (h w : Vec k n) := deletedOneRay_countBounds M ψ nt odd F hom P model γ h w
  let twist := radicalRestriction A (fun i ↦ eval q (P.b i))
  have ej : (j:ℝ)=(m:ℝ)+1-e := by rw [show j=m+1-e from rfl,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have low : 3≤r := three
  by_cases active : twist≠0
  · have dimW : e=r+1 := (rayFrequencySpace_finrank P q).trans (ite_eq_right active)
    have ee : (e:ℝ)=(r:ℝ)+1 := by exact_mod_cast dimW
    have rr : (3:ℝ)≤r := by exact_mod_cast low
    apply finish ((m:ℝ)-r/2) (by rw [ej];linarith)
    intro h w _
    exact ((count h w).2 active).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg qp.le _))
  · have dead := not_not.mp active
    have dimW : e=r := (rayFrequencySpace_finrank P q).trans (ite_eq_left dead)
    have ee : (e:ℝ)=r := by exact_mod_cast dimW
    have five : 5≤r := high.resolve_left active
    by_cases oddRank : Odd r
    · have rr : (5:ℝ)≤r := by exact_mod_cast five
      apply finish ((m:ℝ)-r/2+1/2) (by rw [ej];linarith)
      intro h w hp
      obtain ⟨c,ray⟩ := align h hp
      exact pencil_parallelRay_odd M ψ nt odd hom P model γ oddRank h w ray
    · have six : 6≤r := by by_contra! small;exact oddRank ((show r=5 by omega) ▸ (by decide : Odd 5))
      have rr : (6:ℝ)≤r := by exact_mod_cast six
      apply finish ((m:ℝ)-r/2+1) (by rw [ej];linarith)
      intro h w _
      apply (count h w).1.trans
      change Q*Q^((m:ℝ)-r/2)≤11*Q^((m:ℝ)-r/2+1)
      rw [Real.rpow_add qp,Real.rpow_one,mul_comm Q]
      exact le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg qp.le _) qp.le) (by norm_num)

end DimensionGrowth
