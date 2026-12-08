import OMAStatements.S_mo_474314

namespace OMA.Mo474314Disproof

open OMA.S_mo_474314

private def fin48 (n : Nat) : Fin 48 := ⟨n % 48, Nat.mod_lt _ (by decide)⟩
private def fin177 (n : Nat) : Fin 177 := ⟨n % 177, Nat.mod_lt _ (by decide)⟩

private def adjMask (v : Fin 48) : Nat :=
  match v.val with
  | 0 => 3070
  | 1 => 230013
  | 2 => 690363
  | 3 => 75127567941687
  | 4 => 158810710736943
  | 5 => 268280837177375
  | 6 => 6019
  | 7 => 26949
  | 8 => 29889
  | 9 => 361539
  | 10 => 1381184
  | 11 => 2760837
  | 12 => 5522752
  | 13 => 6834560
  | 14 => 7352704
  | 15 => 25362950
  | 16 => 25462274
  | 17 => 42502150
  | 18 => 85005824
  | 19 => 44181508
  | 20 => 88364032
  | 21 => 105408512
  | 22 => 103837696
  | 23 => 118194176
  | 24 => 110460928
  | 25 => 99221504
  | 26 => 66322432
  | 27 => 51271172096
  | 28 => 94086627328
  | 29 => 456742928384
  | 30 => 499155730432
  | 31 => 3861578252288
  | 32 => 6067043958784
  | 33 => 11582050402304
  | 34 => 5571914760200
  | 35 => 28734002298880
  | 36 => 4691446464536
  | 37 => 26699127324688
  | 38 => 17799955087384
  | 39 => 108866683535360
  | 40 => 110524540911616
  | 41 => 185312806436864
  | 42 => 71558450118696
  | 43 => 195893458370560
  | 44 => 149980257976368
  | 45 => 223750616252448
  | 46 => 181969174396968
  | 47 => 134140418588720
  | _ => 0

private def px (v : Fin 48) : Int :=
  match v.val with
  | 0 => -507
  | 1 => 507
  | 2 => -3
  | 3 => -275
  | 4 => 280
  | 5 => 2
  | 6 => -654
  | 7 => -1572
  | 8 => -2211
  | 9 => 652
  | 10 => 3
  | 11 => -919
  | 12 => -3050
  | 13 => -2661
  | 14 => -5208
  | 15 => 1571
  | 16 => 2208
  | 17 => 920
  | 18 => 3046
  | 19 => -2
  | 20 => -3
  | 21 => -2155
  | 22 => -51001
  | 23 => 2656
  | 24 => 5206
  | 25 => 2158
  | 26 => 51001
  | 27 => 3
  | 28 => -4
  | 29 => 7
  | 30 => -3
  | 31 => -6
  | 32 => -10
  | 33 => 4
  | 34 => -15
  | 35 => 11
  | 36 => -10
  | 37 => 15
  | 38 => 10
  | 39 => -7
  | 40 => -11
  | 41 => 5
  | 42 => -27
  | 43 => 14
  | 44 => 31
  | 45 => -1
  | 46 => -19
  | 47 => 15
  | _ => 0

private def py (v : Fin 48) : Int :=
  match v.val with
  | 0 => -295
  | 1 => -292
  | 2 => 581
  | 3 => -161
  | 4 => -163
  | 5 => 322
  | 6 => -1436
  | 7 => 156
  | 8 => -1273
  | 9 => -1440
  | 10 => -3072
  | 11 => 1284
  | 12 => -4248
  | 13 => 1536
  | 14 => -519
  | 15 => 158
  | 16 => -1273
  | 17 => 1282
  | 18 => -4253
  | 19 => 2555
  | 20 => -58889
  | 21 => 4763
  | 22 => 29444
  | 23 => 1537
  | 24 => -513
  | 25 => 4768
  | 26 => 29442
  | 27 => -4
  | 28 => -9
  | 29 => -7
  | 30 => -11
  | 31 => 2
  | 32 => 0
  | 33 => 0
  | 34 => -7
  | 35 => -1
  | 36 => -27
  | 37 => -6
  | 38 => -23
  | 39 => 10
  | 40 => 7
  | 41 => 8
  | 42 => 2
  | 43 => 9
  | 44 => 5
  | 45 => 16
  | 46 => 24
  | 47 => 23
  | _ => 0

private def edgeU (e : Fin 177) : Fin 48 :=
  fin48 <| match e.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 4
  | 35 => 4
  | 36 => 4
  | 37 => 4
  | 38 => 4
  | 39 => 4
  | 40 => 5
  | 41 => 5
  | 42 => 5
  | 43 => 5
  | 44 => 5
  | 45 => 6
  | 46 => 6
  | 47 => 6
  | 48 => 6
  | 49 => 6
  | 50 => 7
  | 51 => 7
  | 52 => 7
  | 53 => 7
  | 54 => 8
  | 55 => 8
  | 56 => 8
  | 57 => 8
  | 58 => 9
  | 59 => 9
  | 60 => 9
  | 61 => 9
  | 62 => 10
  | 63 => 10
  | 64 => 10
  | 65 => 10
  | 66 => 11
  | 67 => 11
  | 68 => 11
  | 69 => 11
  | 70 => 12
  | 71 => 12
  | 72 => 12
  | 73 => 12
  | 74 => 13
  | 75 => 13
  | 76 => 13
  | 77 => 13
  | 78 => 14
  | 79 => 14
  | 80 => 14
  | 81 => 15
  | 82 => 15
  | 83 => 15
  | 84 => 15
  | 85 => 16
  | 86 => 16
  | 87 => 16
  | 88 => 17
  | 89 => 17
  | 90 => 17
  | 91 => 18
  | 92 => 18
  | 93 => 18
  | 94 => 19
  | 95 => 19
  | 96 => 19
  | 97 => 20
  | 98 => 20
  | 99 => 20
  | 100 => 21
  | 101 => 21
  | 102 => 21
  | 103 => 22
  | 104 => 22
  | 105 => 23
  | 106 => 23
  | 107 => 23
  | 108 => 24
  | 109 => 24
  | 110 => 25
  | 111 => 27
  | 112 => 27
  | 113 => 27
  | 114 => 27
  | 115 => 27
  | 116 => 27
  | 117 => 27
  | 118 => 28
  | 119 => 28
  | 120 => 28
  | 121 => 28
  | 122 => 28
  | 123 => 28
  | 124 => 29
  | 125 => 29
  | 126 => 29
  | 127 => 29
  | 128 => 29
  | 129 => 30
  | 130 => 30
  | 131 => 30
  | 132 => 30
  | 133 => 31
  | 134 => 31
  | 135 => 31
  | 136 => 31
  | 137 => 31
  | 138 => 32
  | 139 => 32
  | 140 => 32
  | 141 => 32
  | 142 => 33
  | 143 => 33
  | 144 => 33
  | 145 => 33
  | 146 => 34
  | 147 => 34
  | 148 => 34
  | 149 => 35
  | 150 => 35
  | 151 => 35
  | 152 => 35
  | 153 => 36
  | 154 => 36
  | 155 => 37
  | 156 => 37
  | 157 => 37
  | 158 => 38
  | 159 => 39
  | 160 => 39
  | 161 => 39
  | 162 => 39
  | 163 => 40
  | 164 => 40
  | 165 => 40
  | 166 => 41
  | 167 => 41
  | 168 => 41
  | 169 => 42
  | 170 => 43
  | 171 => 43
  | 172 => 43
  | 173 => 44
  | 174 => 45
  | 175 => 45
  | 176 => 46
  | _ => 0

private def edgeV (e : Fin 177) : Fin 48 :=
  fin48 <| match e.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 11
  | 10 => 2
  | 11 => 3
  | 12 => 4
  | 13 => 5
  | 14 => 6
  | 15 => 9
  | 16 => 15
  | 17 => 16
  | 18 => 17
  | 19 => 3
  | 20 => 4
  | 21 => 5
  | 22 => 7
  | 23 => 11
  | 24 => 15
  | 25 => 17
  | 26 => 19
  | 27 => 4
  | 28 => 5
  | 29 => 34
  | 30 => 36
  | 31 => 38
  | 32 => 42
  | 33 => 46
  | 34 => 5
  | 35 => 36
  | 36 => 37
  | 37 => 38
  | 38 => 44
  | 39 => 47
  | 40 => 42
  | 41 => 44
  | 42 => 45
  | 43 => 46
  | 44 => 47
  | 45 => 7
  | 46 => 8
  | 47 => 9
  | 48 => 10
  | 49 => 12
  | 50 => 8
  | 51 => 11
  | 52 => 13
  | 53 => 14
  | 54 => 10
  | 55 => 12
  | 56 => 13
  | 57 => 14
  | 58 => 10
  | 59 => 15
  | 60 => 16
  | 61 => 18
  | 62 => 12
  | 63 => 16
  | 64 => 18
  | 65 => 20
  | 66 => 13
  | 67 => 17
  | 68 => 19
  | 69 => 21
  | 70 => 14
  | 71 => 18
  | 72 => 20
  | 73 => 22
  | 74 => 14
  | 75 => 19
  | 76 => 21
  | 77 => 22
  | 78 => 20
  | 79 => 21
  | 80 => 22
  | 81 => 16
  | 82 => 17
  | 83 => 23
  | 84 => 24
  | 85 => 18
  | 86 => 23
  | 87 => 24
  | 88 => 19
  | 89 => 23
  | 90 => 25
  | 91 => 20
  | 92 => 24
  | 93 => 26
  | 94 => 21
  | 95 => 23
  | 96 => 25
  | 97 => 22
  | 98 => 24
  | 99 => 26
  | 100 => 22
  | 101 => 25
  | 102 => 26
  | 103 => 25
  | 104 => 26
  | 105 => 24
  | 106 => 25
  | 107 => 26
  | 108 => 25
  | 109 => 26
  | 110 => 26
  | 111 => 28
  | 112 => 29
  | 113 => 30
  | 114 => 31
  | 115 => 32
  | 116 => 33
  | 117 => 35
  | 118 => 29
  | 119 => 30
  | 120 => 31
  | 121 => 32
  | 122 => 34
  | 123 => 36
  | 124 => 30
  | 125 => 33
  | 126 => 35
  | 127 => 37
  | 128 => 38
  | 129 => 34
  | 130 => 36
  | 131 => 37
  | 132 => 38
  | 133 => 32
  | 134 => 33
  | 135 => 39
  | 136 => 40
  | 137 => 41
  | 138 => 34
  | 139 => 39
  | 140 => 40
  | 141 => 42
  | 142 => 35
  | 143 => 39
  | 144 => 41
  | 145 => 43
  | 146 => 36
  | 147 => 40
  | 148 => 42
  | 149 => 37
  | 150 => 41
  | 151 => 43
  | 152 => 44
  | 153 => 38
  | 154 => 42
  | 155 => 38
  | 156 => 43
  | 157 => 44
  | 158 => 44
  | 159 => 40
  | 160 => 41
  | 161 => 45
  | 162 => 46
  | 163 => 42
  | 164 => 45
  | 165 => 46
  | 166 => 43
  | 167 => 45
  | 168 => 47
  | 169 => 46
  | 170 => 44
  | 171 => 45
  | 172 => 47
  | 173 => 47
  | 174 => 46
  | 175 => 47
  | 176 => 47
  | _ => 0

private def edgeIdx (u v : Fin 48) : Fin 177 :=
  fin177 <| match u.val, v.val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 0, 4 => 3
  | 0, 5 => 4
  | 0, 6 => 5
  | 0, 7 => 6
  | 0, 8 => 7
  | 0, 9 => 8
  | 0, 11 => 9
  | 1, 2 => 10
  | 1, 3 => 11
  | 1, 4 => 12
  | 1, 5 => 13
  | 1, 6 => 14
  | 1, 9 => 15
  | 1, 15 => 16
  | 1, 16 => 17
  | 1, 17 => 18
  | 2, 3 => 19
  | 2, 4 => 20
  | 2, 5 => 21
  | 2, 7 => 22
  | 2, 11 => 23
  | 2, 15 => 24
  | 2, 17 => 25
  | 2, 19 => 26
  | 3, 4 => 27
  | 3, 5 => 28
  | 3, 34 => 29
  | 3, 36 => 30
  | 3, 38 => 31
  | 3, 42 => 32
  | 3, 46 => 33
  | 4, 5 => 34
  | 4, 36 => 35
  | 4, 37 => 36
  | 4, 38 => 37
  | 4, 44 => 38
  | 4, 47 => 39
  | 5, 42 => 40
  | 5, 44 => 41
  | 5, 45 => 42
  | 5, 46 => 43
  | 5, 47 => 44
  | 6, 7 => 45
  | 6, 8 => 46
  | 6, 9 => 47
  | 6, 10 => 48
  | 6, 12 => 49
  | 7, 8 => 50
  | 7, 11 => 51
  | 7, 13 => 52
  | 7, 14 => 53
  | 8, 10 => 54
  | 8, 12 => 55
  | 8, 13 => 56
  | 8, 14 => 57
  | 9, 10 => 58
  | 9, 15 => 59
  | 9, 16 => 60
  | 9, 18 => 61
  | 10, 12 => 62
  | 10, 16 => 63
  | 10, 18 => 64
  | 10, 20 => 65
  | 11, 13 => 66
  | 11, 17 => 67
  | 11, 19 => 68
  | 11, 21 => 69
  | 12, 14 => 70
  | 12, 18 => 71
  | 12, 20 => 72
  | 12, 22 => 73
  | 13, 14 => 74
  | 13, 19 => 75
  | 13, 21 => 76
  | 13, 22 => 77
  | 14, 20 => 78
  | 14, 21 => 79
  | 14, 22 => 80
  | 15, 16 => 81
  | 15, 17 => 82
  | 15, 23 => 83
  | 15, 24 => 84
  | 16, 18 => 85
  | 16, 23 => 86
  | 16, 24 => 87
  | 17, 19 => 88
  | 17, 23 => 89
  | 17, 25 => 90
  | 18, 20 => 91
  | 18, 24 => 92
  | 18, 26 => 93
  | 19, 21 => 94
  | 19, 23 => 95
  | 19, 25 => 96
  | 20, 22 => 97
  | 20, 24 => 98
  | 20, 26 => 99
  | 21, 22 => 100
  | 21, 25 => 101
  | 21, 26 => 102
  | 22, 25 => 103
  | 22, 26 => 104
  | 23, 24 => 105
  | 23, 25 => 106
  | 23, 26 => 107
  | 24, 25 => 108
  | 24, 26 => 109
  | 25, 26 => 110
  | 27, 28 => 111
  | 27, 29 => 112
  | 27, 30 => 113
  | 27, 31 => 114
  | 27, 32 => 115
  | 27, 33 => 116
  | 27, 35 => 117
  | 28, 29 => 118
  | 28, 30 => 119
  | 28, 31 => 120
  | 28, 32 => 121
  | 28, 34 => 122
  | 28, 36 => 123
  | 29, 30 => 124
  | 29, 33 => 125
  | 29, 35 => 126
  | 29, 37 => 127
  | 29, 38 => 128
  | 30, 34 => 129
  | 30, 36 => 130
  | 30, 37 => 131
  | 30, 38 => 132
  | 31, 32 => 133
  | 31, 33 => 134
  | 31, 39 => 135
  | 31, 40 => 136
  | 31, 41 => 137
  | 32, 34 => 138
  | 32, 39 => 139
  | 32, 40 => 140
  | 32, 42 => 141
  | 33, 35 => 142
  | 33, 39 => 143
  | 33, 41 => 144
  | 33, 43 => 145
  | 34, 36 => 146
  | 34, 40 => 147
  | 34, 42 => 148
  | 35, 37 => 149
  | 35, 41 => 150
  | 35, 43 => 151
  | 35, 44 => 152
  | 36, 38 => 153
  | 36, 42 => 154
  | 37, 38 => 155
  | 37, 43 => 156
  | 37, 44 => 157
  | 38, 44 => 158
  | 39, 40 => 159
  | 39, 41 => 160
  | 39, 45 => 161
  | 39, 46 => 162
  | 40, 42 => 163
  | 40, 45 => 164
  | 40, 46 => 165
  | 41, 43 => 166
  | 41, 45 => 167
  | 41, 47 => 168
  | 42, 46 => 169
  | 43, 44 => 170
  | 43, 45 => 171
  | 43, 47 => 172
  | 44, 47 => 173
  | 45, 46 => 174
  | 45, 47 => 175
  | 46, 47 => 176
  | _, _ => 0

private def partner (e : Fin 177) : Option (Fin 177) :=
  match e.val with
  | 3 => some (fin177 11)
  | 4 => some (fin177 19)
  | 7 => some (fin177 45)
  | 8 => some (fin177 14)
  | 9 => some (fin177 22)
  | 11 => some (fin177 3)
  | 13 => some (fin177 20)
  | 14 => some (fin177 8)
  | 17 => some (fin177 59)
  | 18 => some (fin177 24)
  | 19 => some (fin177 4)
  | 20 => some (fin177 13)
  | 22 => some (fin177 9)
  | 24 => some (fin177 18)
  | 26 => some (fin177 67)
  | 29 => some (fin177 154)
  | 31 => some (fin177 35)
  | 33 => some (fin177 40)
  | 35 => some (fin177 31)
  | 36 => some (fin177 158)
  | 39 => some (fin177 41)
  | 40 => some (fin177 33)
  | 41 => some (fin177 39)
  | 42 => some (fin177 176)
  | 45 => some (fin177 7)
  | 49 => some (fin177 54)
  | 53 => some (fin177 56)
  | 54 => some (fin177 49)
  | 56 => some (fin177 53)
  | 59 => some (fin177 17)
  | 61 => some (fin177 63)
  | 63 => some (fin177 61)
  | 65 => some (fin177 71)
  | 67 => some (fin177 26)
  | 69 => some (fin177 75)
  | 71 => some (fin177 65)
  | 73 => some (fin177 78)
  | 75 => some (fin177 69)
  | 77 => some (fin177 79)
  | 78 => some (fin177 73)
  | 79 => some (fin177 77)
  | 84 => some (fin177 86)
  | 86 => some (fin177 84)
  | 90 => some (fin177 95)
  | 93 => some (fin177 98)
  | 95 => some (fin177 90)
  | 98 => some (fin177 93)
  | 102 => some (fin177 103)
  | 103 => some (fin177 102)
  | 107 => some (fin177 108)
  | 108 => some (fin177 107)
  | 113 => some (fin177 118)
  | 115 => some (fin177 120)
  | 117 => some (fin177 125)
  | 118 => some (fin177 113)
  | 120 => some (fin177 115)
  | 123 => some (fin177 129)
  | 125 => some (fin177 117)
  | 128 => some (fin177 131)
  | 129 => some (fin177 123)
  | 131 => some (fin177 128)
  | 136 => some (fin177 139)
  | 137 => some (fin177 143)
  | 139 => some (fin177 136)
  | 141 => some (fin177 147)
  | 143 => some (fin177 137)
  | 145 => some (fin177 150)
  | 147 => some (fin177 141)
  | 150 => some (fin177 145)
  | 152 => some (fin177 156)
  | 154 => some (fin177 29)
  | 156 => some (fin177 152)
  | 158 => some (fin177 36)
  | 162 => some (fin177 164)
  | 164 => some (fin177 162)
  | 168 => some (fin177 171)
  | 171 => some (fin177 168)
  | 176 => some (fin177 42)
  | _ => none

private def allTree : Nat → Nat → Nat → (Nat → Bool) → Bool
  | _, 0, _, _ => true
  | _, 1, lo, f => f lo
  | 0, _ + 2, _, _ => false
  | fuel + 1, n + 2, lo, f =>
    let half := (n + 2) / 2
    allTree fuel half lo f && allTree fuel (n + 2 - half) (lo + half) f

private lemma allTree_true :
    ∀ fuel n lo (f : Nat → Bool), n ≤ 2 ^ fuel → allTree fuel n lo f = true →
      ∀ k, lo ≤ k → k < lo + n → f k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro n lo f hn hf k h1 h2
    have hn1 : n ≤ 1 := by simpa using hn
    match n with
    | 0 => omega
    | 1 =>
      have hk : k = lo := by omega
      subst hk
      exact hf
    | _ + 2 => omega
  | succ fuel ih =>
    intro n lo f hn hf k h1 h2
    match n with
    | 0 => omega
    | 1 =>
      have hk : k = lo := by omega
      subst hk
      exact hf
    | m + 2 =>
      simp only [allTree, Bool.and_eq_true] at hf
      set half := (m + 2) / 2
      have hpow : m + 2 ≤ 2 * 2 ^ fuel := by
        simpa [Nat.pow_succ, Nat.mul_comm] using hn
      by_cases hk : k < lo + half
      · exact ih half lo f (by omega) hf.1 k h1 hk
      · exact ih (m + 2 - half) (lo + half) f (by omega) hf.2 k (by omega) (by omega)

private lemma adjMask_symm :
    ∀ u v : Fin 48, (adjMask u).testBit v.val = (adjMask v).testBit u.val := by decide

private lemma adjMask_loopless :
    ∀ u : Fin 48, (adjMask u).testBit u.val = false := by decide

private lemma hk6 :
    ∀ a b : Fin 6, a ≠ b → (adjMask ⟨a.val, by omega⟩).testBit b.val = true := by decide

private def G : SimpleGraph (Fin 48) where
  Adj u v := (adjMask u).testBit v.val = true
  symm := ⟨fun u v huv => by rw [← adjMask_symm u v]; exact huv⟩
  loopless := ⟨fun u hu => by rw [adjMask_loopless u] at hu; exact Bool.false_ne_true hu⟩

private instance : DecidableRel G.Adj :=
  fun u v => inferInstanceAs (Decidable ((adjMask u).testBit v.val = true))

private lemma minDegree_eq_seven : G.minDegree = 7 := by
  have hle : G.minDegree ≤ 7 := by
    have h6 : G.degree (fin48 6) = 7 := by decide
    simpa [h6] using G.minDegree_le_degree (fin48 6)
  have hge : 7 ≤ G.minDegree :=
    G.le_minDegree_of_forall_le_degree 7 (by decide)
  exact le_antisymm hle hge

private lemma not_colorable_five : ¬ G.Colorable 5 := by
  intro h
  rcases h with ⟨c⟩
  have hcard : Fintype.card (Fin 5) < Fintype.card (Fin 6) := by decide
  obtain ⟨i, j, hij, hceq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 6 => c ⟨k.val, by omega⟩) hcard
  have hadj : G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := hk6 i j hij
  exact c.valid hadj hceq

private def mkPlane (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then x else y)

private def pos (v : Fin 48) : Plane :=
  mkPlane (px v : ℝ) (py v : ℝ)

private lemma pos_zero (v : Fin 48) : pos v 0 = (px v : ℝ) := rfl
private lemma pos_one (v : Fin 48) : pos v 1 = (py v : ℝ) := rfl

private def seg (p q : Plane) : C(unitInterval, Plane) :=
  ⟨fun t => (1 - (t : ℝ)) • p + (t : ℝ) • q, by fun_prop⟩

private lemma seg_zero (p q : Plane) : seg p q 0 = p := by
  ext i
  simp [seg]

private lemma seg_one (p q : Plane) : seg p q 1 = q := by
  ext i
  simp [seg]

private lemma seg_injective {p q : Plane} (hpq : p ≠ q) : Function.Injective (seg p q) := by
  intro s t hst
  have h0 : (1 - (s : ℝ)) * p 0 + (s : ℝ) * q 0 = (1 - (t : ℝ)) * p 0 + (t : ℝ) * q 0 := by
    have := congrArg (fun f : Plane => f 0) hst
    simpa [seg] using this
  have h1 : (1 - (s : ℝ)) * p 1 + (s : ℝ) * q 1 = (1 - (t : ℝ)) * p 1 + (t : ℝ) * q 1 := by
    have := congrArg (fun f : Plane => f 1) hst
    simpa [seg] using this
  have hne : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
    by_cases h0e : p 0 = q 0
    · right
      intro h1e
      apply hpq
      ext i
      fin_cases i
      · exact h0e
      · exact h1e
    · exact Or.inl h0e
  apply Subtype.ext
  rcases hne with h0ne | h1ne
  · have hmul : ((s : ℝ) - (t : ℝ)) * (q 0 - p 0) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hs | hq
    · linarith
    · exact absurd (by linarith) h0ne
  · have hmul : ((s : ℝ) - (t : ℝ)) * (q 1 - p 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hs | hq
    · linarith
    · exact absurd (by linarith) h1ne

private def canonPair : Sym2 (Fin 48) → Fin 48 × Fin 48 :=
  Sym2.lift ⟨fun u v => if u ≤ v then (u, v) else (v, u), by
    intro u v
    by_cases h : u ≤ v
    · by_cases h2 : v ≤ u
      · have heq : u = v := le_antisymm h h2; subst heq; simp
      · simp [h, h2]
    · have h2 : v ≤ u := le_of_not_ge h; simp [h, h2]⟩

private lemma canonPair_sym2 (e : Sym2 (Fin 48)) :
    s((canonPair e).1, (canonPair e).2) = e := by
  refine Sym2.ind (fun u v => ?_) e
  change s((if u ≤ v then (u, v) else (v, u)).1, (if u ≤ v then (u, v) else (v, u)).2) = s(u, v)
  by_cases h : u ≤ v
  · simp [h]
  · simp [h, Sym2.eq_swap]

private lemma canonPair_lt_and_adj (e : G.edgeSet) :
    (canonPair e.1).1 < (canonPair e.1).2 ∧ G.Adj (canonPair e.1).1 (canonPair e.1).2 := by
  rcases e with ⟨e, he⟩
  refine Sym2.ind (fun u v => ?_) e he
  intro huv
  have huv' : G.Adj u v := huv
  have hne : u ≠ v := G.ne_of_adj huv'
  change (if u ≤ v then (u, v) else (v, u)).1 < (if u ≤ v then (u, v) else (v, u)).2 ∧
    G.Adj (if u ≤ v then (u, v) else (v, u)).1 (if u ≤ v then (u, v) else (v, u)).2
  by_cases h : u ≤ v
  · simp only [h, ↓reduceIte]
    exact ⟨lt_of_le_of_ne h hne, huv'⟩
  · simp only [h, ↓reduceIte]
    refine ⟨lt_of_not_ge h, ?_⟩
    show (adjMask v).testBit u.val = true
    rw [← adjMask_symm u v]
    exact huv'

private def edgeToIdx (e : G.edgeSet) : Fin 177 :=
  edgeIdx (canonPair e.1).1 (canonPair e.1).2

private def arc (e : G.edgeSet) : C(unitInterval, Plane) :=
  seg (pos (canonPair e.1).1) (pos (canonPair e.1).2)

private def crossInt (x1 y1 x2 y2 x3 y3 : Int) : Int :=
  (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)

private def detInt (x1 y1 x2 y2 x3 y3 x4 y4 : Int) : Int :=
  (x2 - x1) * (y4 - y3) - (y2 - y1) * (x4 - x3)

private def bboxDisjoint (e1 e2 : Fin 177) : Bool :=
  let u1 := edgeU e1; let v1 := edgeV e1
  let u2 := edgeU e2; let v2 := edgeV e2
  let x1a := px u1; let x1b := px v1; let x2a := px u2; let x2b := px v2
  let y1a := py u1; let y1b := py v1; let y2a := py u2; let y2b := py v2
  (decide (x1a < x2a) && decide (x1a < x2b) && decide (x1b < x2a) && decide (x1b < x2b)) ||
  (decide (x2a < x1a) && decide (x2a < x1b) && decide (x2b < x1a) && decide (x2b < x1b)) ||
  (decide (y1a < y2a) && decide (y1a < y2b) && decide (y1b < y2a) && decide (y1b < y2b)) ||
  (decide (y2a < y1a) && decide (y2a < y1b) && decide (y2b < y1a) && decide (y2b < y1b))

private def orientDisjoint (e1 e2 : Fin 177) : Bool :=
  let u1 := edgeU e1; let v1 := edgeV e1
  let u2 := edgeU e2; let v2 := edgeV e2
  let c1 := crossInt (px u1) (py u1) (px v1) (py v1) (px u2) (py u2)
  let c2 := crossInt (px u1) (py u1) (px v1) (py v1) (px v2) (py v2)
  if (decide (0 ≤ c1) && decide (0 ≤ c2) && (decide (0 < c1) || decide (0 < c2))) ||
     (decide (c1 ≤ 0) && decide (c2 ≤ 0) && (decide (c1 < 0) || decide (c2 < 0))) then true
  else
  let c3 := crossInt (px u2) (py u2) (px v2) (py v2) (px u1) (py u1)
  let c4 := crossInt (px u2) (py u2) (px v2) (py v2) (px v1) (py v1)
  (decide (0 ≤ c3) && decide (0 ≤ c4) && (decide (0 < c3) || decide (0 < c4))) ||
  (decide (c3 ≤ 0) && decide (c4 ≤ 0) && (decide (c3 < 0) || decide (c4 < 0)))

private def disjointCert (e1 e2 : Fin 177) : Bool :=
  bboxDisjoint e1 e2 || orientDisjoint e1 e2

private def pairOk (i j : Nat) : Bool :=
  let e1 := fin177 i; let e2 := fin177 j
  (partner e1 == some e2) || disjointCert e1 e2

private lemma pos_inj_ok :
    allTree 6 48 0 (fun u => allTree 6 48 0 (fun v =>
      (u == v) || (px (fin48 u) != px (fin48 v)) || (py (fin48 u) != py (fin48 v)))) = true := by decide

private lemma edgeIdx_ok :
    allTree 6 48 0 (fun u => allTree 6 48 0 (fun v =>
      !(decide (u < v) && (adjMask (fin48 u)).testBit v) ||
      (edgeU (edgeIdx (fin48 u) (fin48 v)) == fin48 u &&
       edgeV (edgeIdx (fin48 u) (fin48 v)) == fin48 v))) = true := by decide

private lemma partner_symm_ok :
    allTree 8 177 0 (fun i =>
      match partner (fin177 i) with
      | none => true
      | some e2 => partner e2 == some (fin177 i)) = true := by decide

private lemma partner_det_ok :
    allTree 8 177 0 (fun i =>
      match partner (fin177 i) with
      | none => true
      | some e2 =>
        detInt (px (edgeU (fin177 i))) (py (edgeU (fin177 i))) (px (edgeV (fin177 i))) (py (edgeV (fin177 i)))
               (px (edgeU e2)) (py (edgeU e2)) (px (edgeV e2)) (py (edgeV e2)) != 0) = true := by decide

private def vertEdgeOk (i : Nat) : Bool :=
  let e := fin177 i
  let u := edgeU e; let v := edgeV e
  let xu := px u; let yu := py u; let xv := px v; let yv := py v
  allTree 6 48 0 (fun w =>
    let wf := fin48 w
    (wf == u) || (wf == v) ||
    let xw := px wf; let yw := py wf
    (decide (xw < xu) && decide (xw < xv)) ||
    (decide (xu < xw) && decide (xv < xw)) ||
    (decide (yw < yu) && decide (yw < yv)) ||
    (decide (yu < yw) && decide (yv < yw)) ||
    (crossInt xu yu xv yv xw yw != 0))

private lemma vert_ok_0 : allTree 6 60 0 vertEdgeOk = true := by decide
private lemma vert_ok_1 : allTree 6 60 60 vertEdgeOk = true := by decide
private lemma vert_ok_2 : allTree 6 57 120 vertEdgeOk = true := by decide

private def rowPairOk (i : Nat) : Bool :=
  allTree 8 (177 - (i + 1)) (i + 1) (fun j => pairOk i j)

private lemma pairs_ok_00 : allTree 2 4 0 rowPairOk = true := by decide
private lemma pairs_ok_01 : allTree 2 4 4 rowPairOk = true := by decide
private lemma pairs_ok_02 : allTree 2 4 8 rowPairOk = true := by decide
private lemma pairs_ok_03 : allTree 2 4 12 rowPairOk = true := by decide
private lemma pairs_ok_04 : allTree 2 4 16 rowPairOk = true := by decide
private lemma pairs_ok_05 : allTree 2 4 20 rowPairOk = true := by decide
private lemma pairs_ok_06 : allTree 2 4 24 rowPairOk = true := by decide
private lemma pairs_ok_07 : allTree 2 4 28 rowPairOk = true := by decide
private lemma pairs_ok_08 : allTree 2 4 32 rowPairOk = true := by decide
private lemma pairs_ok_09 : allTree 2 4 36 rowPairOk = true := by decide
private lemma pairs_ok_10 : allTree 2 4 40 rowPairOk = true := by decide
private lemma pairs_ok_11 : allTree 2 4 44 rowPairOk = true := by decide
private lemma pairs_ok_12 : allTree 3 6 48 rowPairOk = true := by decide
private lemma pairs_ok_13 : allTree 3 6 54 rowPairOk = true := by decide
private lemma pairs_ok_14 : allTree 3 6 60 rowPairOk = true := by decide
private lemma pairs_ok_15 : allTree 3 6 66 rowPairOk = true := by decide
private lemma pairs_ok_16 : allTree 3 6 72 rowPairOk = true := by decide
private lemma pairs_ok_17 : allTree 3 6 78 rowPairOk = true := by decide
private lemma pairs_ok_18 : allTree 3 6 84 rowPairOk = true := by decide
private lemma pairs_ok_19 : allTree 4 15 90 rowPairOk = true := by decide
private lemma pairs_ok_20 : allTree 5 20 105 rowPairOk = true := by decide
private lemma pairs_ok_21 : allTree 5 25 125 rowPairOk = true := by decide
private lemma pairs_ok_22 : allTree 5 27 150 rowPairOk = true := by decide

private lemma fin48_val (v : Fin 48) : fin48 v.val = v := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt v.isLt

private lemma fin177_val (e : Fin 177) : fin177 e.val = e := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt e.isLt

private lemma pos_injective : Function.Injective pos := by
  intro u v huv
  have h1 := allTree_true 6 48 0 _ (by decide) pos_inj_ok u.val (Nat.zero_le _) u.isLt
  have h2 := allTree_true 6 48 0 _ (by decide) h1 v.val (Nat.zero_le _) v.isLt
  rw [fin48_val, fin48_val] at h2
  have hx : px u = px v := by
    have h0 := congrArg (fun p : Plane => p 0) huv
    simp only [pos_zero] at h0
    exact_mod_cast h0
  have hy : py u = py v := by
    have h1' := congrArg (fun p : Plane => p 1) huv
    simp only [pos_one] at h1'
    exact_mod_cast h1'
  simp only [hx, hy, bne_self_eq_false, Bool.or_false, beq_iff_eq] at h2
  exact Fin.ext h2

private lemma edgeToIdx_endpoints (e : G.edgeSet) :
    edgeU (edgeToIdx e) = (canonPair e.1).1 ∧ edgeV (edgeToIdx e) = (canonPair e.1).2 := by
  have ⟨hlt, hadj⟩ := canonPair_lt_and_adj e
  set u := (canonPair e.1).1
  set v := (canonPair e.1).2
  have h1 := allTree_true 6 48 0 _ (by decide) edgeIdx_ok u.val (Nat.zero_le _) u.isLt
  have h2 := allTree_true 6 48 0 _ (by decide) h1 v.val (Nat.zero_le _) v.isLt
  rw [fin48_val, fin48_val] at h2
  have hlt' : u.val < v.val := hlt
  have hadj' : (adjMask u).testBit v.val = true := hadj
  simpa [edgeToIdx, hlt', hadj'] using h2

private lemma edgeToIdx_injective : Function.Injective edgeToIdx := by
  intro e1 e2 h
  have h1 := edgeToIdx_endpoints e1
  have h2 := edgeToIdx_endpoints e2
  rw [h] at h1
  have hu : (canonPair e1.1).1 = (canonPair e2.1).1 := h1.1.symm.trans h2.1
  have hv : (canonPair e1.1).2 = (canonPair e2.1).2 := h1.2.symm.trans h2.2
  apply Subtype.ext
  rw [← canonPair_sym2 e1.1, ← canonPair_sym2 e2.1, hu, hv]

private lemma arc_eq_seg (e : G.edgeSet) :
    arc e = seg (pos (edgeU (edgeToIdx e))) (pos (edgeV (edgeToIdx e))) := by
  have ⟨hu, hv⟩ := edgeToIdx_endpoints e
  simp [arc, hu, hv]

private lemma vert_not_on_open_seg (e : Fin 177) (v : Fin 48)
    (hu : edgeU e ≠ edgeV e) :
    pos v ∉ edgeInterior (seg (pos (edgeU e)) (pos (edgeV e))) := by
  rintro ⟨t, ht, htv⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hx : (px v : ℝ) = (1 - (t : ℝ)) * (px (edgeU e) : ℝ) + (t : ℝ) * (px (edgeV e) : ℝ) := by
    have := congrArg (fun p : Plane => p 0) htv
    simpa [seg, pos_zero] using this.symm
  have hy : (py v : ℝ) = (1 - (t : ℝ)) * (py (edgeU e) : ℝ) + (t : ℝ) * (py (edgeV e) : ℝ) := by
    have := congrArg (fun p : Plane => p 1) htv
    simpa [seg, pos_one] using this.symm
  have hrow : vertEdgeOk e.val = true := by
    by_cases h1 : e.val < 60
    · exact allTree_true 6 60 0 vertEdgeOk (by decide) vert_ok_0 e.val (Nat.zero_le _) h1
    · by_cases h2 : e.val < 120
      · exact allTree_true 6 60 60 vertEdgeOk (by decide) vert_ok_1 e.val (by omega) (by omega)
      · exact allTree_true 6 57 120 vertEdgeOk (by decide) vert_ok_2 e.val (by omega) (by omega)
  unfold vertEdgeOk at hrow
  have hve := allTree_true 6 48 0 _ (by decide) hrow v.val (Nat.zero_le _) v.isLt
  rw [fin177_val, fin48_val] at hve
  by_cases hv1 : v = edgeU e
  · subst hv1
    have hinj := seg_injective (fun h => hu (pos_injective h))
    have ht0' : t = 0 := hinj (by rw [htv, seg_zero])
    rw [ht0'] at ht0
    exact lt_irrefl 0 ht0
  · by_cases hv2 : v = edgeV e
    · subst hv2
      have hinj := seg_injective (fun h => hu (pos_injective h))
      have ht1' : t = 1 := hinj (by rw [htv, seg_one])
      rw [ht1'] at ht1
      exact lt_irrefl 1 ht1
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
        decide_eq_true_eq, ne_eq, hv1, hv2, false_or] at hve
      rcases hve with (((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩) | hcr
      · have a' : (px v : ℝ) < (px (edgeU e) : ℝ) := by exact_mod_cast a
        have b' : (px v : ℝ) < (px (edgeV e) : ℝ) := by exact_mod_cast b
        nlinarith
      · have a' : (px (edgeU e) : ℝ) < (px v : ℝ) := by exact_mod_cast a
        have b' : (px (edgeV e) : ℝ) < (px v : ℝ) := by exact_mod_cast b
        nlinarith
      · have a' : (py v : ℝ) < (py (edgeU e) : ℝ) := by exact_mod_cast a
        have b' : (py v : ℝ) < (py (edgeV e) : ℝ) := by exact_mod_cast b
        nlinarith
      · have a' : (py (edgeU e) : ℝ) < (py v : ℝ) := by exact_mod_cast a
        have b' : (py (edgeV e) : ℝ) < (py v : ℝ) := by exact_mod_cast b
        nlinarith
      · apply hcr
        have h0 : (crossInt (px (edgeU e)) (py (edgeU e)) (px (edgeV e)) (py (edgeV e)) (px v) (py v) : ℝ) = 0 := by
          unfold crossInt
          push_cast
          rw [hx, hy]
          ring
        exact_mod_cast h0

private lemma rowPairOk_all (i : Nat) (hi : i < 177) : rowPairOk i = true := by
  by_cases h00 : i < 4
  · exact allTree_true 2 4 0 rowPairOk (by decide) pairs_ok_00 i (by omega) (by omega)
  · by_cases h01 : i < 8
    · exact allTree_true 2 4 4 rowPairOk (by decide) pairs_ok_01 i (by omega) (by omega)
    · by_cases h02 : i < 12
      · exact allTree_true 2 4 8 rowPairOk (by decide) pairs_ok_02 i (by omega) (by omega)
      · by_cases h03 : i < 16
        · exact allTree_true 2 4 12 rowPairOk (by decide) pairs_ok_03 i (by omega) (by omega)
        · by_cases h04 : i < 20
          · exact allTree_true 2 4 16 rowPairOk (by decide) pairs_ok_04 i (by omega) (by omega)
          · by_cases h05 : i < 24
            · exact allTree_true 2 4 20 rowPairOk (by decide) pairs_ok_05 i (by omega) (by omega)
            · by_cases h06 : i < 28
              · exact allTree_true 2 4 24 rowPairOk (by decide) pairs_ok_06 i (by omega) (by omega)
              · by_cases h07 : i < 32
                · exact allTree_true 2 4 28 rowPairOk (by decide) pairs_ok_07 i (by omega) (by omega)
                · by_cases h08 : i < 36
                  · exact allTree_true 2 4 32 rowPairOk (by decide) pairs_ok_08 i (by omega) (by omega)
                  · by_cases h09 : i < 40
                    · exact allTree_true 2 4 36 rowPairOk (by decide) pairs_ok_09 i (by omega) (by omega)
                    · by_cases h10 : i < 44
                      · exact allTree_true 2 4 40 rowPairOk (by decide) pairs_ok_10 i (by omega) (by omega)
                      · by_cases h11 : i < 48
                        · exact allTree_true 2 4 44 rowPairOk (by decide) pairs_ok_11 i (by omega) (by omega)
                        · by_cases h12 : i < 54
                          · exact allTree_true 3 6 48 rowPairOk (by decide) pairs_ok_12 i (by omega) (by omega)
                          · by_cases h13 : i < 60
                            · exact allTree_true 3 6 54 rowPairOk (by decide) pairs_ok_13 i (by omega) (by omega)
                            · by_cases h14 : i < 66
                              · exact allTree_true 3 6 60 rowPairOk (by decide) pairs_ok_14 i (by omega) (by omega)
                              · by_cases h15 : i < 72
                                · exact allTree_true 3 6 66 rowPairOk (by decide) pairs_ok_15 i (by omega) (by omega)
                                · by_cases h16 : i < 78
                                  · exact allTree_true 3 6 72 rowPairOk (by decide) pairs_ok_16 i (by omega) (by omega)
                                  · by_cases h17 : i < 84
                                    · exact allTree_true 3 6 78 rowPairOk (by decide) pairs_ok_17 i (by omega) (by omega)
                                    · by_cases h18 : i < 90
                                      · exact allTree_true 3 6 84 rowPairOk (by decide) pairs_ok_18 i (by omega) (by omega)
                                      · by_cases h19 : i < 105
                                        · exact allTree_true 4 15 90 rowPairOk (by decide) pairs_ok_19 i (by omega) (by omega)
                                        · by_cases h20 : i < 125
                                          · exact allTree_true 5 20 105 rowPairOk (by decide) pairs_ok_20 i (by omega) (by omega)
                                          · by_cases h21 : i < 150
                                            · exact allTree_true 5 25 125 rowPairOk (by decide) pairs_ok_21 i (by omega) (by omega)
                                            · exact allTree_true 5 27 150 rowPairOk (by decide) pairs_ok_22 i (by omega) (by omega)

private lemma convex_combo_ne_zero {t a b : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hsum : (1 - t) * a + t * b = 0)
    (hsign : (0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b)) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ (a < 0 ∨ b < 0))) : False := by
  rcases hsign with ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩ <;> nlinarith

private lemma bbox_sep_absurd {s t x1a x1b x2a x2b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (heq : (1 - s) * x1a + s * x1b = (1 - t) * x2a + t * x2b)
    (h1 : x1a < x2a) (h2 : x1a < x2b) (h3 : x1b < x2a) (h4 : x1b < x2b) : False := by
  have ha : (1 - s) * x1a + s * x1b < x2a := by nlinarith
  have hb : (1 - s) * x1a + s * x1b < x2b := by nlinarith
  nlinarith

private lemma disjoint_of_cert (e1 e2 : Fin 177) (hcert : disjointCert e1 e2 = true) :
    ∀ p, p ∉ edgeInterior (seg (pos (edgeU e1)) (pos (edgeV e1))) ∩
             edgeInterior (seg (pos (edgeU e2)) (pos (edgeV e2))) := by
  intro p hp
  rcases hp with ⟨⟨s, hs, hsp⟩, ⟨t, ht, htp⟩⟩
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hpx1 : p 0 = (1 - (s : ℝ)) * (px (edgeU e1) : ℝ) + (s : ℝ) * (px (edgeV e1) : ℝ) := by
    have := congrArg (fun q : Plane => q 0) hsp; simpa [seg, pos_zero] using this.symm
  have hpy1 : p 1 = (1 - (s : ℝ)) * (py (edgeU e1) : ℝ) + (s : ℝ) * (py (edgeV e1) : ℝ) := by
    have := congrArg (fun q : Plane => q 1) hsp; simpa [seg, pos_one] using this.symm
  have hpx2 : p 0 = (1 - (t : ℝ)) * (px (edgeU e2) : ℝ) + (t : ℝ) * (px (edgeV e2) : ℝ) := by
    have := congrArg (fun q : Plane => q 0) htp; simpa [seg, pos_zero] using this.symm
  have hpy2 : p 1 = (1 - (t : ℝ)) * (py (edgeU e2) : ℝ) + (t : ℝ) * (py (edgeV e2) : ℝ) := by
    have := congrArg (fun q : Plane => q 1) htp; simpa [seg, pos_one] using this.symm
  unfold disjointCert at hcert
  rcases Bool.or_eq_true _ _ |>.mp hcert with hbb | hor
  · unfold bboxDisjoint at hbb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbb
    rcases hbb with ((⟨⟨⟨a, b⟩, c⟩, d⟩ | ⟨⟨⟨a, b⟩, c⟩, d⟩) | ⟨⟨⟨a, b⟩, c⟩, d⟩) | ⟨⟨⟨a, b⟩, c⟩, d⟩
    · exact bbox_sep_absurd hs0 hs1 ht0 ht1 (hpx1.symm.trans hpx2)
        (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c) (by exact_mod_cast d)
    · exact bbox_sep_absurd ht0 ht1 hs0 hs1 (hpx2.symm.trans hpx1)
        (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c) (by exact_mod_cast d)
    · exact bbox_sep_absurd hs0 hs1 ht0 ht1 (hpy1.symm.trans hpy2)
        (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c) (by exact_mod_cast d)
    · exact bbox_sep_absurd ht0 ht1 hs0 hs1 (hpy2.symm.trans hpy1)
        (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c) (by exact_mod_cast d)
  · set c1 := crossInt (px (edgeU e1)) (py (edgeU e1)) (px (edgeV e1)) (py (edgeV e1)) (px (edgeU e2)) (py (edgeU e2))
    set c2 := crossInt (px (edgeU e1)) (py (edgeU e1)) (px (edgeV e1)) (py (edgeV e1)) (px (edgeV e2)) (py (edgeV e2))
    set c3 := crossInt (px (edgeU e2)) (py (edgeU e2)) (px (edgeV e2)) (py (edgeV e2)) (px (edgeU e1)) (py (edgeU e1))
    set c4 := crossInt (px (edgeU e2)) (py (edgeU e2)) (px (edgeV e2)) (py (edgeV e2)) (px (edgeV e1)) (py (edgeV e1))
    have hlin1 : (1 - (t : ℝ)) * (c1 : ℝ) + (t : ℝ) * (c2 : ℝ) = 0 := by
      simp only [c1, c2, crossInt]
      push_cast
      have hx : (1 - (t : ℝ)) * (px (edgeU e2) : ℝ) + (t : ℝ) * (px (edgeV e2) : ℝ) =
                (1 - (s : ℝ)) * (px (edgeU e1) : ℝ) + (s : ℝ) * (px (edgeV e1) : ℝ) := hpx2.symm.trans hpx1
      have hy : (1 - (t : ℝ)) * (py (edgeU e2) : ℝ) + (t : ℝ) * (py (edgeV e2) : ℝ) =
                (1 - (s : ℝ)) * (py (edgeU e1) : ℝ) + (s : ℝ) * (py (edgeV e1) : ℝ) := hpy2.symm.trans hpy1
      linear_combination ((px (edgeV e1) : ℝ) - (px (edgeU e1) : ℝ)) * hy -
                         ((py (edgeV e1) : ℝ) - (py (edgeU e1) : ℝ)) * hx
    have hlin2 : (1 - (s : ℝ)) * (c3 : ℝ) + (s : ℝ) * (c4 : ℝ) = 0 := by
      simp only [c3, c4, crossInt]
      push_cast
      have hx : (1 - (s : ℝ)) * (px (edgeU e1) : ℝ) + (s : ℝ) * (px (edgeV e1) : ℝ) =
                (1 - (t : ℝ)) * (px (edgeU e2) : ℝ) + (t : ℝ) * (px (edgeV e2) : ℝ) := hpx1.symm.trans hpx2
      have hy : (1 - (s : ℝ)) * (py (edgeU e1) : ℝ) + (s : ℝ) * (py (edgeV e1) : ℝ) =
                (1 - (t : ℝ)) * (py (edgeU e2) : ℝ) + (t : ℝ) * (py (edgeV e2) : ℝ) := hpy1.symm.trans hpy2
      linear_combination ((px (edgeV e2) : ℝ) - (px (edgeU e2) : ℝ)) * hy -
                         ((py (edgeV e2) : ℝ) - (py (edgeU e2) : ℝ)) * hx
    have hor' :
        ((0 ≤ c1 ∧ 0 ≤ c2 ∧ (0 < c1 ∨ 0 < c2)) ∨ (c1 ≤ 0 ∧ c2 ≤ 0 ∧ (c1 < 0 ∨ c2 < 0))) ∨
        ((0 ≤ c3 ∧ 0 ≤ c4 ∧ (0 < c3 ∨ 0 < c4)) ∨ (c3 ≤ 0 ∧ c4 ≤ 0 ∧ (c3 < 0 ∨ c4 < 0))) := by
      unfold orientDisjoint at hor
      change (if (decide (0 ≤ c1) && decide (0 ≤ c2) && (decide (0 < c1) || decide (0 < c2))) ||
                 (decide (c1 ≤ 0) && decide (c2 ≤ 0) && (decide (c1 < 0) || decide (c2 < 0))) then true
              else (decide (0 ≤ c3) && decide (0 ≤ c4) && (decide (0 < c3) || decide (0 < c4))) ||
                   (decide (c3 ≤ 0) && decide (c4 ≤ 0) && (decide (c3 < 0) || decide (c4 < 0)))) = true at hor
      split at hor
      · left
        rename_i hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩
        · exact Or.inl ⟨a, b, c⟩
        · exact Or.inr ⟨a, b, c⟩
      · right
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hor
        rcases hor with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩
        · exact Or.inl ⟨a, b, c⟩
        · exact Or.inr ⟨a, b, c⟩
    rcases hor' with h12 | h34
    · refine convex_combo_ne_zero ht0 ht1 hlin1 ?_
      rcases h12 with ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩
      · exact Or.inl ⟨by exact_mod_cast ha, by exact_mod_cast hb, Or.inl (by exact_mod_cast hc)⟩
      · exact Or.inl ⟨by exact_mod_cast ha, by exact_mod_cast hb, Or.inr (by exact_mod_cast hc)⟩
      · exact Or.inr ⟨by exact_mod_cast ha, by exact_mod_cast hb, Or.inl (by exact_mod_cast hc)⟩
      · exact Or.inr ⟨by exact_mod_cast ha, by exact_mod_cast hb, Or.inr (by exact_mod_cast hc)⟩
    · refine convex_combo_ne_zero hs0 hs1 hlin2 ?_
      rcases h34 with ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩
      · exact Or.inl ⟨by exact_mod_cast ha, by exact_mod_cast hb, Or.inl (by exact_mod_cast hc)⟩
      · exact Or.inl ⟨by exact_mod_cast ha, by exact_mod_cast hb, Or.inr (by exact_mod_cast hc)⟩
      · exact Or.inr ⟨by exact_mod_cast ha, by exact_mod_cast hb, Or.inl (by exact_mod_cast hc)⟩
      · exact Or.inr ⟨by exact_mod_cast ha, by exact_mod_cast hb, Or.inr (by exact_mod_cast hc)⟩

private lemma partner_symm (e1 e2 : Fin 177) (h : partner e1 = some e2) : partner e2 = some e1 := by
  have hs := allTree_true 8 177 0 _ (by decide) partner_symm_ok e1.val (Nat.zero_le _) e1.isLt
  rw [fin177_val, h] at hs
  simpa using hs

private lemma disjoint_of_not_partner (e1 e2 : Fin 177) (hne : e1 ≠ e2) (hnp : partner e1 ≠ some e2) :
    ∀ p, p ∉ edgeInterior (seg (pos (edgeU e1)) (pos (edgeV e1))) ∩
             edgeInterior (seg (pos (edgeU e2)) (pos (edgeV e2))) := by
  intro p hp
  by_cases hlt : e1.val < e2.val
  · have hrow := rowPairOk_all e1.val e1.isLt
    have hp_ok := allTree_true 8 (177 - (e1.val + 1)) (e1.val + 1) _ (by omega) hrow e2.val (by omega) (by omega)
    unfold pairOk at hp_ok
    rw [fin177_val, fin177_val] at hp_ok
    have hcert : disjointCert e1 e2 = true := by simpa [hnp] using hp_ok
    exact disjoint_of_cert e1 e2 hcert p hp
  · have hlt2 : e2.val < e1.val := by
      have : e1.val ≠ e2.val := fun h => hne (Fin.ext h)
      omega
    have hnp2 : partner e2 ≠ some e1 := fun h => hnp (partner_symm e2 e1 h)
    have hrow := rowPairOk_all e2.val e2.isLt
    have hp_ok := allTree_true 8 (177 - (e2.val + 1)) (e2.val + 1) _ (by omega) hrow e1.val (by omega) (by omega)
    unfold pairOk at hp_ok
    rw [fin177_val, fin177_val] at hp_ok
    have hcert : disjointCert e2 e1 = true := by simpa [hnp2] using hp_ok
    exact disjoint_of_cert e2 e1 hcert p ⟨hp.2, hp.1⟩

private lemma unique_inter_of_partner (e1 e2 : Fin 177) (hp : partner e1 = some e2) :
    Set.Subsingleton (edgeInterior (seg (pos (edgeU e1)) (pos (edgeV e1))) ∩
                      edgeInterior (seg (pos (edgeU e2)) (pos (edgeV e2)))) := by
  intro p1 hp1 p2 hp2
  rcases hp1 with ⟨⟨s1, _, hs1p⟩, ⟨t1, _, ht1p⟩⟩
  rcases hp2 with ⟨⟨s2, _, hs2p⟩, ⟨t2, _, ht2p⟩⟩
  have hdet := allTree_true 8 177 0 _ (by decide) partner_det_ok e1.val (Nat.zero_le _) e1.isLt
  rw [fin177_val, hp] at hdet
  simp only [bne_iff_ne, ne_eq] at hdet
  have hdetR : (detInt (px (edgeU e1)) (py (edgeU e1)) (px (edgeV e1)) (py (edgeV e1))
                       (px (edgeU e2)) (py (edgeU e2)) (px (edgeV e2)) (py (edgeV e2)) : ℝ) ≠ 0 := by
    exact_mod_cast hdet
  have hx1 : (1 - (s1 : ℝ)) * (px (edgeU e1) : ℝ) + (s1 : ℝ) * (px (edgeV e1) : ℝ) =
             (1 - (t1 : ℝ)) * (px (edgeU e2) : ℝ) + (t1 : ℝ) * (px (edgeV e2) : ℝ) := by
    have a := congrArg (fun q : Plane => q 0) hs1p
    have b := congrArg (fun q : Plane => q 0) ht1p
    simpa [seg, pos_zero] using a.trans b.symm
  have hy1 : (1 - (s1 : ℝ)) * (py (edgeU e1) : ℝ) + (s1 : ℝ) * (py (edgeV e1) : ℝ) =
             (1 - (t1 : ℝ)) * (py (edgeU e2) : ℝ) + (t1 : ℝ) * (py (edgeV e2) : ℝ) := by
    have a := congrArg (fun q : Plane => q 1) hs1p
    have b := congrArg (fun q : Plane => q 1) ht1p
    simpa [seg, pos_one] using a.trans b.symm
  have hx2 : (1 - (s2 : ℝ)) * (px (edgeU e1) : ℝ) + (s2 : ℝ) * (px (edgeV e1) : ℝ) =
             (1 - (t2 : ℝ)) * (px (edgeU e2) : ℝ) + (t2 : ℝ) * (px (edgeV e2) : ℝ) := by
    have a := congrArg (fun q : Plane => q 0) hs2p
    have b := congrArg (fun q : Plane => q 0) ht2p
    simpa [seg, pos_zero] using a.trans b.symm
  have hy2 : (1 - (s2 : ℝ)) * (py (edgeU e1) : ℝ) + (s2 : ℝ) * (py (edgeV e1) : ℝ) =
             (1 - (t2 : ℝ)) * (py (edgeU e2) : ℝ) + (t2 : ℝ) * (py (edgeV e2) : ℝ) := by
    have a := congrArg (fun q : Plane => q 1) hs2p
    have b := congrArg (fun q : Plane => q 1) ht2p
    simpa [seg, pos_one] using a.trans b.symm
  have hmul : ((s1 : ℝ) - (s2 : ℝ)) *
      (detInt (px (edgeU e1)) (py (edgeU e1)) (px (edgeV e1)) (py (edgeV e1))
              (px (edgeU e2)) (py (edgeU e2)) (px (edgeV e2)) (py (edgeV e2)) : ℝ) = 0 := by
    unfold detInt
    push_cast
    linear_combination ((py (edgeV e2) : ℝ) - (py (edgeU e2) : ℝ)) * (hx1 - hx2) -
                       ((px (edgeV e2) : ℝ) - (px (edgeU e2) : ℝ)) * (hy1 - hy2)
  have hs_eq : (s1 : ℝ) = (s2 : ℝ) := by
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h hdetR
  have hsub : s1 = s2 := Subtype.ext hs_eq
  rw [← hs1p, ← hs2p, hsub]

private lemma isOnePlanar_G : IsOnePlanar G := by
  refine ⟨pos, arc, pos_injective, ?_, ?_, ?_, ?_⟩
  · intro e
    have ⟨hlt, _⟩ := canonPair_lt_and_adj e
    exact seg_injective (fun h => ne_of_lt hlt (pos_injective h))
  · intro e
    rw [arc, seg_zero, seg_one, ← Sym2.map_mk, canonPair_sym2]
  · intro e v
    rw [arc_eq_seg]
    have ⟨hlt, _⟩ := canonPair_lt_and_adj e
    have ⟨hu, hv⟩ := edgeToIdx_endpoints e
    exact vert_not_on_open_seg (edgeToIdx e) v (by rw [hu, hv]; exact ne_of_lt hlt)
  · intro e ⟨f1, p1⟩ hf1 ⟨f2, p2⟩ hf2
    rcases hf1 with ⟨hne1, hp1⟩
    rcases hf2 with ⟨hne2, hp2⟩
    rw [arc_eq_seg e, arc_eq_seg f1] at hp1
    rw [arc_eq_seg e, arc_eq_seg f2] at hp2
    have hidx1 : edgeToIdx e ≠ edgeToIdx f1 := fun h => hne1 (edgeToIdx_injective h.symm)
    have hidx2 : edgeToIdx e ≠ edgeToIdx f2 := fun h => hne2 (edgeToIdx_injective h.symm)
    have hp1' : partner (edgeToIdx e) = some (edgeToIdx f1) := by
      by_contra hnp
      exact disjoint_of_not_partner (edgeToIdx e) (edgeToIdx f1) hidx1 hnp p1 hp1
    have hp2' : partner (edgeToIdx e) = some (edgeToIdx f2) := by
      by_contra hnp
      exact disjoint_of_not_partner (edgeToIdx e) (edgeToIdx f2) hidx2 hnp p2 hp2
    have hfeq : f1 = f2 := edgeToIdx_injective (Option.some.inj (hp1'.symm.trans hp2'))
    subst hfeq
    have hpeq : p1 = p2 := unique_inter_of_partner (edgeToIdx e) (edgeToIdx f1) hp1' hp1 hp2
    exact Prod.ext rfl hpeq

end OMA.Mo474314Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474314.main) := by
  intro h
  exact OMA.Mo474314Disproof.not_colorable_five
    (h (Fin 48) OMA.Mo474314Disproof.G OMA.Mo474314Disproof.isOnePlanar_G
      (Or.inr OMA.Mo474314Disproof.minDegree_eq_seven))
