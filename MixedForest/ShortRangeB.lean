import MixedForest.ShortSchedule
namespace MixedForest
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem extendBand (k : Nat) (h : eachBelow k (fun j => cycleTable 5 (10+j))=true)
    (hi : cycleTable 5 (10+k)=true) :
    eachBelow (k+1) (fun j => cycleTable 5 (10+j))=true := by
  change (cycleTable 5 (10+k) && eachBelow k (fun j => cycleTable 5 (10+j)))=true
  rw [Bool.and_eq_true]; exact ⟨hi,h⟩

private theorem band10 : cycleTable 5 10=true := by decide +kernel
private theorem band11 : cycleTable 5 11=true := by decide +kernel
private theorem band12 : cycleTable 5 12=true := by decide +kernel
private theorem band13 : cycleTable 5 13=true := by decide +kernel
private theorem band14 : cycleTable 5 14=true := by decide +kernel
private theorem band15 : cycleTable 5 15=true := by decide +kernel
private theorem band16 : cycleTable 5 16=true := by decide +kernel
private theorem band17 : cycleTable 5 17=true := by decide +kernel
private theorem band18 : cycleTable 5 18=true := by decide +kernel
private theorem band19 : cycleTable 5 19=true := by decide +kernel
private theorem band20 : cycleTable 5 20=true := by decide +kernel
private theorem band21 : cycleTable 5 21=true := by decide +kernel
private theorem band22 : cycleTable 5 22=true := by decide +kernel
private theorem band23 : cycleTable 5 23=true := by decide +kernel
private theorem band24 : cycleTable 5 24=true := by decide +kernel
private theorem band25 : cycleTable 5 25=true := by decide +kernel
private theorem band26 : cycleTable 5 26=true := by decide +kernel
private theorem band27 : cycleTable 5 27=true := by decide +kernel
private theorem band28 : cycleTable 5 28=true := by decide +kernel
private theorem band29 : cycleTable 5 29=true := by decide +kernel
private theorem band30 : cycleTable 5 30=true := by decide +kernel
private theorem band31 : cycleTable 5 31=true := by decide +kernel
private theorem band32 : cycleTable 5 32=true := by decide +kernel
private theorem band33 : cycleTable 5 33=true := by decide +kernel
private theorem band34 : cycleTable 5 34=true := by decide +kernel
private theorem band35 : cycleTable 5 35=true := by decide +kernel
private theorem band36 : cycleTable 5 36=true := by decide +kernel
private theorem band37 : cycleTable 5 37=true := by decide +kernel
private theorem band38 : cycleTable 5 38=true := by decide +kernel
private theorem band39 : cycleTable 5 39=true := by decide +kernel
private theorem band40 : cycleTable 5 40=true := by decide +kernel
private theorem band41 : cycleTable 5 41=true := by decide +kernel
private theorem band42 : cycleTable 5 42=true := by decide +kernel
private theorem band43 : cycleTable 5 43=true := by decide +kernel
private theorem band44 : cycleTable 5 44=true := by decide +kernel
private theorem band45 : cycleTable 5 45=true := by decide +kernel
private theorem band46 : cycleTable 5 46=true := by decide +kernel
private theorem band47 : cycleTable 5 47=true := by decide +kernel
private theorem band48 : cycleTable 5 48=true := by decide +kernel
private theorem band49 : cycleTable 5 49=true := by decide +kernel
private theorem band50 : cycleTable 5 50=true := by decide +kernel
private theorem band51 : cycleTable 5 51=true := by decide +kernel
private theorem band52 : cycleTable 5 52=true := by decide +kernel
private theorem band53 : cycleTable 5 53=true := by decide +kernel
private theorem band54 : cycleTable 5 54=true := by decide +kernel
private theorem band55 : cycleTable 5 55=true := by decide +kernel
private theorem band56 : cycleTable 5 56=true := by decide +kernel
private theorem band57 : cycleTable 5 57=true := by decide +kernel
private theorem band58 : cycleTable 5 58=true := by decide +kernel
private theorem band59 : cycleTable 5 59=true := by decide +kernel
private theorem band60 : cycleTable 5 60=true := by decide +kernel
private theorem band61 : cycleTable 5 61=true := by decide +kernel
private theorem band62 : cycleTable 5 62=true := by decide +kernel
private theorem band63 : cycleTable 5 63=true := by decide +kernel

theorem checkedShort5 : cycleTest 5=true := by
  have h0 : eachBelow 0 (fun j => cycleTable 5 (10+j))=true := rfl
  have h1 := extendBand 0 h0 band10
  have h2 := extendBand 1 h1 band11
  have h3 := extendBand 2 h2 band12
  have h4 := extendBand 3 h3 band13
  have h5 := extendBand 4 h4 band14
  have h6 := extendBand 5 h5 band15
  have h7 := extendBand 6 h6 band16
  have h8 := extendBand 7 h7 band17
  have h9 := extendBand 8 h8 band18
  have h10 := extendBand 9 h9 band19
  have h11 := extendBand 10 h10 band20
  have h12 := extendBand 11 h11 band21
  have h13 := extendBand 12 h12 band22
  have h14 := extendBand 13 h13 band23
  have h15 := extendBand 14 h14 band24
  have h16 := extendBand 15 h15 band25
  have h17 := extendBand 16 h16 band26
  have h18 := extendBand 17 h17 band27
  have h19 := extendBand 18 h18 band28
  have h20 := extendBand 19 h19 band29
  have h21 := extendBand 20 h20 band30
  have h22 := extendBand 21 h21 band31
  have h23 := extendBand 22 h22 band32
  have h24 := extendBand 23 h23 band33
  have h25 := extendBand 24 h24 band34
  have h26 := extendBand 25 h25 band35
  have h27 := extendBand 26 h26 band36
  have h28 := extendBand 27 h27 band37
  have h29 := extendBand 28 h28 band38
  have h30 := extendBand 29 h29 band39
  have h31 := extendBand 30 h30 band40
  have h32 := extendBand 31 h31 band41
  have h33 := extendBand 32 h32 band42
  have h34 := extendBand 33 h33 band43
  have h35 := extendBand 34 h34 band44
  have h36 := extendBand 35 h35 band45
  have h37 := extendBand 36 h36 band46
  have h38 := extendBand 37 h37 band47
  have h39 := extendBand 38 h38 band48
  have h40 := extendBand 39 h39 band49
  have h41 := extendBand 40 h40 band50
  have h42 := extendBand 41 h41 band51
  have h43 := extendBand 42 h42 band52
  have h44 := extendBand 43 h43 band53
  have h45 := extendBand 44 h44 band54
  have h46 := extendBand 45 h45 band55
  have h47 := extendBand 46 h46 band56
  have h48 := extendBand 47 h47 band57
  have h49 := extendBand 48 h48 band58
  have h50 := extendBand 49 h49 band59
  have h51 := extendBand 50 h50 band60
  have h52 := extendBand 51 h51 band61
  have h53 := extendBand 52 h52 band62
  have h54 := extendBand 53 h53 band63
  exact h54
end MixedForest
