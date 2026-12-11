/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.PositiveBinaryFlagChart
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel

/-! Polynomial equations for one nonsingular binary output on a prescribed
hyperplane. A quotient matrix and two lifts exhibit surjectivity; the
polar identity is tested on the kernel of the same quotient matrix. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Existence on precisely the specified hyperplane, with the dimension
of the singular span recorded as in the number-field counting statement. -/
def hasOneBinaryOutput {k : Type} [Field k] {n : ℕ} (F : Poly k n) (H : Submodule k (Vec k n)) : Prop :=
  ∃ E S, oneBinaryOutput F E S H ∧ finrank k S+3=n

structure SingleOutputFrame (R : Type) (n : ℕ) where
  B : Matrix (Fin 2) (Fin n) R
  lifts : Fin 2 → Vec R n
  covector : Vec R n
  active : Vec R n
  Q : Matrix (Fin 2) (Fin 2) R

abbrev SingleOutputIndex (n : ℕ) := (Fin 2 × Fin n) ⊕ ((Fin 2 × Fin n) ⊕ (Fin n ⊕ (Fin n ⊕ (Fin 2 × Fin 2))))
abbrev SingleOutputTests := Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ (Unit ⊕ (Fin 2 ⊕ (Fin 2 × Fin 2))))
abbrev SingleOutputArguments := Unit ⊕ (Unit ⊕ Fin 2)

namespace SingleOutputFrame

variable {R L : Type} {n : ℕ}

def entries (P : SingleOutputFrame R n) : SingleOutputIndex n → R :=
  Sum.elim (fun i ↦ P.B i.1 i.2) (Sum.elim (fun i ↦ P.lifts i.1 i.2)
    (Sum.elim P.covector (Sum.elim P.active (fun i ↦ P.Q i.1 i.2))))

def read (v : SingleOutputIndex n → R) : SingleOutputFrame R n where
  B := Matrix.of (fun i j ↦ v (.inl (i,j)))
  lifts := fun i j ↦ v (.inr (.inl (i,j)))
  covector := fun i ↦ v (.inr (.inr (.inl i)))
  active := fun i ↦ v (.inr (.inr (.inr (.inl i))))
  Q := Matrix.of (fun i j ↦ v (.inr (.inr (.inr (.inr (i,j))))))

theorem read_entries (P : SingleOutputFrame R n) : read P.entries=P := by cases P; rfl

def map [CommRing R] [CommRing L] (φ : R →+* L) (P : SingleOutputFrame R n) : SingleOutputFrame L n :=
  ⟨P.B.map φ,fun i ↦ φ ∘ P.lifts i,φ ∘ P.covector,φ ∘ P.active,P.Q.map φ⟩

theorem map_read [CommRing R] [CommRing L] (φ : R →+* L) (v : SingleOutputIndex n → R) :
    (read v).map φ=read (φ ∘ v) := rfl

theorem map_map {T : Type} [CommRing R] [CommRing L] [CommRing T] (φ : R →+* L) (θ : L →+* T)
    (P : SingleOutputFrame R n) : (P.map φ).map θ=P.map (θ.comp φ) := rfl

section
variable [CommRing R]
def tests (P : SingleOutputFrame R n) (a : Vec R n) : SingleOutputTests → R :=
  Sum.elim (fun i ↦ a ⬝ᵥ P.lifts i) (Sum.elim (fun i ↦ (P.B *ᵥ P.lifts i.1) i.2 - (Pi.single i.1 1 : Vec R 2) i.2)
    (Sum.elim (fun _ ↦ a ⬝ᵥ P.active) (Sum.elim (fun i ↦ (P.B *ᵥ P.active) i) (fun i ↦ P.Q i.1 i.2-P.Q i.2 i.1))))

def openValue (P : SingleOutputFrame R n) (a : Vec R n) (j : Fin n) : R :=
  a j*(P.covector ⬝ᵥ P.active)*P.Q.det

def arguments (P : SingleOutputFrame R n) (a d x : Vec R n) : SingleOutputArguments → R :=
  Sum.elim (fun _ ↦ a ⬝ᵥ x) (Sum.elim (fun _ ↦ a ⬝ᵥ d) (fun i ↦ (P.B *ᵥ d) i))

def errorValue (P : SingleOutputFrame R n) (F : Poly R n) (d x : Vec R n) : R :=
  positivePolarValue F d x-(P.covector ⬝ᵥ d)*((P.B *ᵥ x) ⬝ᵥ P.Q *ᵥ (P.B *ᵥ x))

variable [CommRing L] (φ : R →+* L)

theorem tests_map (P : SingleOutputFrame R n) (a : Vec R n) (i : SingleOutputTests) :
    φ (P.tests a i)=(P.map φ).tests (φ ∘ a) i := by
  rcases i with h|⟨p,q⟩|h|h|⟨p,q⟩
  · exact φ.map_dotProduct a (P.lifts h)
  · change φ (_-_) = _-_
    rw [map_sub,φ.map_mulVec,Pi.single_apply,Pi.single_apply]
    split <;> simp [map]
  · exact φ.map_dotProduct a P.active
  · exact φ.map_mulVec P.B P.active h
  · exact φ.map_sub (P.Q p q) (P.Q q p)

theorem openValue_map (P : SingleOutputFrame R n) (a : Vec R n) (j : Fin n) :
    φ (P.openValue a j)=(P.map φ).openValue (φ ∘ a) j := by
  simp only [openValue,map_mul,φ.map_dotProduct,φ.map_det]
  rfl

theorem arguments_map (P : SingleOutputFrame R n) (a d x : Vec R n) (i : SingleOutputArguments) :
    φ (P.arguments a d x i)=(P.map φ).arguments (φ ∘ a) (φ ∘ d) (φ ∘ x) i := by
  rcases i with h|h|h
  · exact φ.map_dotProduct a x
  · exact φ.map_dotProduct a d
  · exact φ.map_mulVec P.B d h

theorem errorValue_map (P : SingleOutputFrame R n) (F : Poly R n) (d x : Vec R n) :
    φ (P.errorValue F d x)=(P.map φ).errorValue (MvPolynomial.map φ F) (φ ∘ d) (φ ∘ x) := by
  have pol : φ (positivePolarValue F d x)=positivePolarValue (MvPolynomial.map φ F) (φ ∘ d) (φ ∘ x) := by
    simp only [positivePolarValue,map_sum,map_mul,MvPolynomial.map_eval,←pderiv_map,Function.comp_apply]
  have mulVec (r s : ℕ) (M : Matrix (Fin r) (Fin s) R) (y : Vec R s) :
      φ ∘ (M *ᵥ y)=M.map φ *ᵥ (φ ∘ y) := funext (φ.map_mulVec M y)
  simp only [errorValue,map_sub,map_mul,pol,φ.map_dotProduct,mulVec]
  rfl
end

end SingleOutputFrame

private theorem singleOutputTests_iff {k : Type} [Field k] {n : ℕ} (P : SingleOutputFrame k n) (a : Vec k n) :
    (∀ i,P.tests a i=0) ↔ (∀ i,a ⬝ᵥ P.lifts i=0) ∧ (∀ i,P.B *ᵥ P.lifts i=Pi.single i 1) ∧
      a ⬝ᵥ P.active=0 ∧ P.B *ᵥ P.active=0 ∧ P.Q.IsSymm := by
  constructor
  · intro h
    exact ⟨fun i ↦ h (.inl i),fun i ↦ funext fun j ↦ sub_eq_zero.mp (h (.inr (.inl (i,j)))),
      h (.inr (.inr (.inl ()))),funext fun i ↦ h (.inr (.inr (.inr (.inl i)))),
      Matrix.IsSymm.ext fun i j ↦ sub_eq_zero.mp (h (.inr (.inr (.inr (.inr (j,i))))))⟩
  · rintro ⟨lifts,axes,active,ker,sym⟩ (i|⟨i,j⟩|_|i|⟨i,j⟩)
    · exact lifts i
    · exact sub_eq_zero.mpr (congrFun (axes i) j)
    · exact active
    · exact congrFun ker i
    · exact sub_eq_zero.mpr (sym.apply j i)

private theorem singleOutputError_iff {k : Type} [Field k] {n : ℕ} (P : SingleOutputFrame k n)
    (F : Poly k n) (a : Vec k n) :
    (¬∃ d x,(∀ i,P.arguments a d x i=0) ∧ P.errorValue F d x≠0) ↔
      ∀ d x,a ⬝ᵥ x=0 → a ⬝ᵥ d=0 → P.B *ᵥ d=0 →
        eval x (polar F d)=(P.covector ⬝ᵥ d)*quad P.Q (P.B *ᵥ x) := by
  have err (d x) : P.errorValue F d x=0 ↔
      eval x (polar F d)=(P.covector ⬝ᵥ d)*quad P.Q (P.B *ᵥ x) := by
    rw [SingleOutputFrame.errorValue,sub_eq_zero,eval_polar_eq_dot_gradient]
    rfl
  constructor
  · intro none d x hx hd hb
    apply (err d x).mp
    by_contra falseVal
    refine none ⟨d,x,?_,falseVal⟩
    rintro (_|_|i)
    · exact hx
    · exact hd
    · exact congrFun hb i
  · rintro identity ⟨d,x,h,bad⟩
    exact bad ((err d x).mpr (identity d x (h (.inl ())) (h (.inr (.inl ()))) (funext fun i ↦ h (.inr (.inr i)))))

/-- The frame tests exhibit both quotient axes and an active vector.
Absence of a counterexample tests the polar identity exactly on the
prescribed hyperplane and the kernel of the exhibited binary quotient. -/
theorem hasOneBinaryOutput_iff_frame {k : Type} [Field k] {n : ℕ} (F : Poly k n) (a : Vec k n) :
    hasOneBinaryOutput F (dotProductEquiv k (Fin n) a).ker ↔
      ∃ (j : Fin n) (P : SingleOutputFrame k n),((∀ i,P.tests a i=0) ∧ P.openValue a j≠0) ∧
        ¬∃ d x,(∀ i,P.arguments a d x i=0) ∧ P.errorValue F d x≠0 := by
  classical
  let H := (dotProductEquiv k (Fin n) a).ker
  constructor
  · rintro ⟨E,S,⟨es,sh,dim,L,u,Q,sur,nonzero,sym,det,ker,_,identity⟩,_⟩
    obtain ⟨B,v,ext,ax⟩ := quotientMap_frameData L sur
    obtain ⟨g,extg⟩ := u.exists_extend
    let b := (dotProductEquiv k (Fin n)).symm g
    have bv (s : S) : b ⬝ᵥ s.val = u s :=
      (DFunLike.congr_fun (dotProductEquiv k _ |>.apply_symm_apply g) s.val).trans (DFunLike.congr_fun extg s)
    obtain ⟨z,nz⟩ : ∃ z : S,u z≠0 := not_forall.mp (fun zero ↦ nonzero (LinearMap.ext zero))
    have normal : a≠0 := by
      intro eq
      rw [eq,map_zero,LinearMap.ker_zero,finrank_top,finrank_fin_fun] at dim
      omega
    obtain ⟨j,pivot⟩ : ∃ j,a j≠0 := not_forall.mp (fun h ↦ normal (funext h))
    let P : SingleOutputFrame k n := ⟨B,v,b,z.val,Q⟩
    have active := sh z.property
    refine ⟨j,P,⟨(singleOutputTests_iff P a).mpr ⟨fun i ↦ (ax i).1,fun i ↦ (ax i).2,active,?_,sym⟩,
      mul_ne_zero (mul_ne_zero pivot ((bv z).symm ▸ nz)) det⟩,(singleOutputError_iff P F a).mpr ?_⟩
    · exact (ext ⟨z.val,active⟩).trans ((ker _).mpr z.property)
    · intro d x hx hd hb
      have ds := (ker ⟨d,hd⟩).mp ((ext ⟨d,hd⟩).symm.trans hb)
      exact (identity ⟨d,ds⟩ ⟨x,hx⟩).trans (by rw [←bv ⟨d,ds⟩,←ext ⟨x,hx⟩])
  · rintro ⟨j,P,⟨eqs,good⟩,identity⟩
    obtain ⟨pair,det⟩ := mul_ne_zero_iff.mp good
    obtain ⟨pivot,active⟩ := mul_ne_zero_iff.mp pair
    obtain ⟨hv,axes,hz,bz,sym⟩ := (singleOutputTests_iff P a).mp eqs
    let L := P.B.mulVecLin.comp H.subtype
    let S := L.ker.map H.subtype
    let u := (dotProductEquiv k _ P.covector).comp S.subtype
    let E := u.ker.map S.subtype
    have kernel (x : H) : L x=0 ↔ x.val∈S := by
      exact ⟨fun h ↦ ⟨x,h,rfl⟩,fun ⟨y,hy,eq⟩ ↦ (Subtype.ext eq : y=x) ▸ hy⟩
    have ku (d : S) : u d=0 ↔ d.val∈E := by
      exact ⟨fun h ↦ ⟨d,h,rfl⟩,fun ⟨y,hy,eq⟩ ↦ (Subtype.ext eq : y=d) ▸ hy⟩
    have onto : Function.Surjective L := by
      let v (i) : H := ⟨P.lifts i,hv i⟩
      have val (i) : L (v i)=Pi.single i 1 := axes i
      intro t
      refine ⟨∑ i,t i • v i,?_⟩
      rw [map_sum]; simp only [map_smul,val]
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    have nz : a≠0 := fun h ↦ pivot (congrFun h j)
    have dim : finrank k H+1=n := by
      simpa [H] using (dotProductEquiv k (Fin n) a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr nz)
    have restrict : S≤H := by rintro _ ⟨s,_,rfl⟩; exact s.property
    have z : P.active∈S := (kernel ⟨P.active,hz⟩).mp bz
    refine ⟨E,S,⟨?_,restrict,dim,L,u,P.Q,onto,fun zero ↦ active (DFunLike.congr_fun zero ⟨P.active,z⟩),
      sym,det,kernel,ku,?_⟩,?_⟩
    · rintro _ ⟨s,_,rfl⟩; exact s.property
    · intro d x
      exact (singleOutputError_iff P F a).mp identity d.val x.val x.property (restrict d.property)
        ((kernel ⟨d.val,restrict d.property⟩).mpr d.property)
    · have rank := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun] at rank
      change finrank k (L.ker.map H.subtype)+3=n
      rw [Submodule.finrank_map_subtype_eq]
      omega

end DimensionGrowth
