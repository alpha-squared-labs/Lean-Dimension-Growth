/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ChartProjection
import Mathlib.Algebra.MvPolynomial.Funext

/-! A finite set of coefficient tests preserving whether a system contains
a linear space of prescribed dimension. The frame entries are eliminated
over the parameter ring, including the minor imposing its full rank. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private def frameRead {R : Type} {n m : ℕ} (x : Vec R (n*m)) : Matrix (Fin n) (Fin m) R :=
  Matrix.of (fun i j ↦ x (finProdFinEquiv (i,j)))

private def onFrame {R : Type} [CommRing R] {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) (F : Poly R n) : Poly R m :=
  aeval (fun i ↦ ∑ j,C (A i j)*X j) F

private theorem frame_map {R S : Type} [CommRing R] [CommRing S] {n m : ℕ}
    (φ : R →+* S) (A : Matrix (Fin n) (Fin m) R) (F : Poly R n) :
    map φ (onFrame A F)=onFrame (A.map φ) (map φ F) := by
  simp only [onFrame,map_aeval_eq_aeval_map_map,map_sum,map_mul,map_C,map_X,Matrix.map_apply]

private theorem frame_eval {k : Type} [Field k] {n m : ℕ} (A : Matrix (Fin n) (Fin m) k)
    (F : Poly k n) (x : Vec k m) : eval x (onFrame A F)=eval (A *ᵥ x) F := by
  change aeval (R:=k) x (aeval _ F)=_
  rw [comp_aeval_apply]
  have eq (i : Fin n) : aeval (R:=k) x (∑ j,C (A i j)*X j)=(A *ᵥ x) i := by
    simp [mulVec,dotProduct]
  simp only [eq]
  rfl

/-- Coefficient tests for the existence, over an algebraically closed
specialization, of a full-rank m-column matrix on whose span every
equation vanishes. No common degree or characteristic restriction enters. -/
theorem linearSpaceInSystem_reductionTests {R : Type} [CommRing R] {n s : ℕ} (m : ℕ) (f : Fin s → Poly R n) :
    ∃ T : Finset R,∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l),(∀ r∈T,φ r=0 ↔ ψ r=0) →
      ((∃ A : Matrix (Fin n) (Fin m) k,m≤A.rank ∧ ∀ x i,eval (A *ᵥ x) (map φ (f i))=0) ↔
       (∃ A : Matrix (Fin n) (Fin m) l,m≤A.rank ∧ ∀ x i,eval (A *ᵥ x) (map ψ (f i))=0)) := by
  classical
  let Y : Matrix (Fin n) (Fin m) (Poly R (n*m)) := frameRead X
  let P (i : Fin s) := onFrame Y (map (C : R →+* Poly R (n*m)) (f i))
  let V := Finset.univ.biUnion (fun i ↦ (P i).support)
  let I := Fin s × ↥V
  let e := Fintype.equivFin I
  let eqs (j : Fin (Fintype.card I)) := (P (e.symm j).1).coeff (e.symm j).2.val
  let Charts := (Fin m ↪ Fin n) × (Fin m ↪ Fin m)
  let minor (c : Charts) := (Y.submatrix c.1 c.2).det
  choose D decision using (fun c : Charts ↦ chart_elimination_over_parameters (minor c) eqs)
  let functions (U : PrimeSpectrum.BasicConstructibleSetData R) := insert U.f (Finset.univ.image U.g)
  let T := Finset.univ.biUnion (fun c ↦ (D c).biUnion functions)
  have reduce {k : Type} [Field k] [IsAlgClosed k] (φ : R →+* k) :
      (∃ M : Matrix (Fin n) (Fin m) k,m≤M.rank ∧ ∀ x i,eval (M *ᵥ x) (map φ (f i))=0) ↔
        ∃ c : Charts,∃ U∈D c,(∀ i,φ (U.g i)=0) ∧ φ U.f≠0 := by
    have conditions (y : Vec k (n*m)) : (∀ i,eval₂ φ y (eqs i)=0) ↔ ∀ x i,eval (frameRead y *ᵥ x) (map φ (f i))=0 := by
      let ev := eval₂Hom φ y
      have base : ev.comp (C : R →+* Poly R (n*m))=φ := RingHom.ext (fun r ↦ eval₂_C ..)
      have mat : Y.map ev=frameRead (n:=n) (m:=m) y := by ext i j; exact eval₂_X ..
      have pol (i : Fin s) : map ev (P i)=onFrame (frameRead y) (map φ (f i)) := by
        dsimp only [P]
        rw [frame_map,mat,MvPolynomial.map_map,base]
      constructor
      · intro zero x i
        rw [← frame_eval,← pol]
        have van : map ev (P i)=0 := by
          ext a
          simp only [coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
          by_cases mem : a∈(P i).support
          · have av : a∈V := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩
            let id : I := (i,⟨a,av⟩)
            have z := zero (e id)
            change ev (eqs (e id))=0 at z
            simpa only [eqs,Equiv.symm_apply_apply,id] using z
          · rw [notMem_support_iff.mp mem,map_zero]
        rw [van,map_zero]
      · intro zero j
        let id := e.symm j
        have van : map ev (P id.1)=0 := MvPolynomial.funext (fun x ↦ by rw [pol,frame_eval,zero,map_zero])
        have co := congrArg (fun g : Poly k m ↦ g.coeff id.2.val) van
        change ev (eqs j)=0
        simpa only [eqs,id,coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using co
    have det (y : Vec k (n*m)) (c : Charts) : eval₂ φ y (minor c)=((frameRead y).submatrix c.1 c.2).det := by
      change (eval₂Hom φ y) _=_
      rw [show minor c=_ from rfl,(eval₂Hom φ y).map_det]
      apply congrArg Matrix.det
      ext i j
      exact eval₂_X ..
    constructor
    · rintro ⟨M,rank,zero⟩
      obtain ⟨a,b,good⟩ := (flagFrame_rank_iff_minor M m).mp rank
      let y (j : Fin (n*m)) := M (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
      have eq : frameRead y=M := by
        ext i j
        change M (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2=_
        rw [Equiv.symm_apply_apply]
      refine ⟨(a,b),(decision (a,b) k φ).mp ⟨y,(conditions y).mpr (eq.symm ▸ zero),?_⟩⟩
      rwa [det,eq]
    · rintro ⟨c,D⟩
      obtain ⟨y,zero,nz⟩ := (decision c k φ).mpr D
      exact ⟨frameRead y,(flagFrame_rank_iff_minor _ _).mpr ⟨c.1,c.2,(det y c) ▸ nz⟩,(conditions y).mp zero⟩
  refine ⟨T,?_⟩
  intro k l _ _ _ _ φ ψ agree
  rw [reduce,reduce]
  apply exists_congr
  intro c
  apply exists_congr
  intro U
  apply and_congr_right
  intro mem
  have transfer (r) (hr : r∈functions U) := agree r
    (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨U,mem,hr⟩⟩)
  exact and_congr (forall_congr' fun i ↦ transfer _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    (not_congr (transfer _ (Finset.mem_insert_self ..)))

/-- An m-dimensional vector space in the singular cone over its ground field. -/
def hasSingularLinearSpace {k : Type} [Field k] {n : ℕ} (F : Poly k n) (m : ℕ) : Prop :=
  ∃ U : Submodule k (Vec k n),finrank k U=m ∧ (U : Set _)⊆singularCone F

private theorem singularFrame {k : Type} [Field k] {n m : ℕ} (F : Poly k n) :
    hasSingularLinearSpace F m ↔ ∃ A : Matrix (Fin n) (Fin m) k,m≤A.rank ∧ ∀ x,A *ᵥ x∈singularCone F := by
  constructor
  · rintro ⟨U,dim,sub⟩
    let b := Module.finBasisOfFinrankEq k U dim
    let A : Matrix (Fin n) (Fin m) k := Matrix.of (fun i j ↦ (b j).val i)
    have range : A.mulVecLin.range=U := by
      rw [A.range_mulVecLin,show A.col=U.subtype ∘ b from rfl,Set.range_comp,← Submodule.map_span,b.span_eq,
        Submodule.map_top,U.range_subtype]
    exact ⟨A,by rw [← finrank_range_mulVecLin,range,dim],fun x ↦ sub (range ▸ LinearMap.mem_range_self A.mulVecLin x)⟩
  · rintro ⟨A,rank,sub⟩
    have dim := (A.rank_le_card_width.trans_eq (Fintype.card_fin _)).antisymm rank
    exact ⟨A.mulVecLin.range,(finrank_range_mulVecLin _).trans dim,fun _ ⟨x,eq⟩ ↦ eq ▸ sub x⟩

/-- Outside a nonzero algebraic integer of norm polynomially bounded in
the coefficients, the existence of a geometric singular m-plane is the
same in the residue fibre and in characteristic zero. -/
theorem singularLinearSpace_reductionCertificate (K : Type) [Field K] [NumberField K] (n m : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.totalDegree≤3 →
      (∀ v∈F.support,integralWidth (F.coeff v : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),ρ z≠0 →
        (hasSingularLinearSpace (geometric (map ρ F)) m ↔ hasSingularLinearSpace (geometric f) m) := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X (e i) : Poly ℤ p))
  let eqs : Fin (n+1) → Poly (Poly ℤ p) n := Fin.cons P (fun i ↦ pderiv i P)
  obtain ⟨H,test⟩ := linearSpaceInSystem_reductionTests m eqs
  obtain ⟨D,cert⟩ := tests_normProduct K H
  refine ⟨D,?_⟩
  intro F T big deg width f
  let t (i : Fin p) := F.coeff (e.symm i).val
  let θ := (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have model : map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using affineFromCoefficients_recover F deg
  have narrow (i) : integralWidth (t i : K) T := by
    by_cases h : (e.symm i).val∈F.support
    · exact width _ h
    change integralWidth (F.coeff _ : K) T
    rw [notMem_support_iff.mp h]
    exact ⟨isIntegral_zero,fun v ↦ by simp [Module.finrank_pos.ne',(by linarith : 0≤T)]⟩
  obtain ⟨z,nz,sz,keep⟩ := cert T t big narrow
  refine ⟨z,nz,sz,?_⟩
  intro k _ ρ good
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  let r := (algebraMap k (Alg k)).comp ρ
  have inj : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
  have same (v) (hv : v∈H) : (r.comp θ) v=0 ↔ (g.comp θ) v=0 := by
    change algebraMap k (Alg k) (ρ (θ v))=0 ↔ g (θ v)=0
    rw [map_eq_zero_iff _ (algebraMap k (Alg k)).injective,map_eq_zero_iff _ inj]
    exact keep (RingHom.ker ρ) good v hv
  have orig : map (g.comp θ) P=geometric f := by rw [←MvPolynomial.map_map,model]; exact (MvPolynomial.map_map ..).symm
  have red : map (r.comp θ) P=geometric (map ρ F) := by rw [←MvPolynomial.map_map,model]; exact (MvPolynomial.map_map ..).symm
  have functor := test (Alg k) (Alg K) (r.comp θ) (g.comp θ) same
  rw [singularFrame,singularFrame]
  simpa only [eqs,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,←pderiv_map,orig,red,singularCone,Set.mem_ofPred_eq] using functor

/-- With singular codimension three, a geometric singular (n-4)-plane
is itself a maximal linear singular component of the original equation. -/
theorem spanCase_four_of_singularSpace {K : Type} [Field K] {n : ℕ} {F : Poly K n}
    (hn : 5≤n) (cod : singularCodim F 3) (existsSpace : hasSingularLinearSpace (geometric F) (n-4)) :
    spanCase F 4 := by
  obtain ⟨U,dim,inc⟩ := existsSpace
  obtain ⟨d,sd,cd⟩ := cod
  have positive : finrank (Alg K) U=(n-5)+1 := by omega
  have prime := (subspaceIdeal_dimension U positive).1.2.1
  have closed : closedCone (U : Set (Vec (Alg K) n)) := ⟨subspace_zeroLocus U,fun c x hx ↦ U.smul_mem c hx⟩
  refine ⟨(U : Set _),⟨closed,prime,inc,?_⟩,?_⟩
  · rw [subspace_affineDim,sd,show finrank (Alg K) U=d by omega]
  · rw [Submodule.span_eq,dim]
    omega

end DimensionGrowth
