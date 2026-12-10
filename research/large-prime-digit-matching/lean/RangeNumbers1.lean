import RangeIndex
import RationalRecords
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RationalSparse.Range
def tree023 : Tree := .b 7 [.b 7 [.c [7,9,19,33,8],.c [7,9,19,33,1],.c [7,9,41,1,8],.c [7,9,1,8,19],.c [7,9,1,19,33],.c [7,3,25,35,2]],.b 7 [.c [7,9,41,19,33],.c [7,9,41,19,1],.c [7,9,41,1,8],.c [7,9,41,19,1],.c [7,9,41,19,1],.c [7,25,35,3,2]],.b 7 [.c [7,3,41,8,40],.c [7,3,25,8,17],.c [7,9,41,1,8],.c [7,3,25,33,40],.c [7,3,25,2,20],.c [7,3,25,33,40]],.b 7 [.c [7,9,41,19,4],.c [7,8,9,41,19],.c [7,9,41,1,8],.c [7,9,41,19,1],.c [7,9,41,19,1],.c [7,25,35,3,4]],.b 7 [.c [7,8,9,41,19],.c [7,8,9,41,19],.c [7,8,1,9,41],.c [7,9,41,19,1],.c [7,9,41,19,1],.c [7,8,1,19,41]],.b 7 [.c [7,9,41,19,8],.c [7,9,41,19,1],.c [7,9,41,1,8],.c [7,9,41,19,1],.c [7,9,41,19,1],.c [7,41,3,33,40]]]
theorem pass023 : Refutes rec023 := from_check rec023 tree023 (by decide +kernel)
def tree025 : Tree := .b 7 [.c [7,4,18,9,19],.c [7,4,1,9,19],.c [7,4,18,1,9],.c [7,20,2,3,25],.c [7,25,3,2,20]]
theorem pass025 : Refutes rec025 := from_check rec025 tree025 (by decide +kernel)
def tree040 : Tree := .b 3 [.c [3,7,8,17,2,5],.c [3,7,8,18,1,10],.c [3,7,8,21,1,10],.c [3,23,8,1,10,18],.c [3,24,7,1,10,18],.c [3,7,8,26,2,5]]
theorem pass040 : Refutes rec040 := from_check rec040 tree040 (by decide +kernel)
def tree047 : Tree := .b 7 [.c [7,8,17,2,3],.c [7,8,18,1,6],.c [7,8,19,1,6],.c [7,8,22,2,3],.c [7,24,1,6,18]]
theorem pass047 : Refutes rec047 := from_check rec047 tree047 (by decide +kernel)
def tree052 : Tree := .b 7 [.b 7 [.c [7,10,42,33,9],.c [7,10,42,1,9],.c [7,10,42,33,1],.c [7,10,42,1,9],.c [7,10,42,1,6],.c [7,26,1,6,25]],.b 7 [.c [7,10,42,2,9],.c [7,10,42,1,9],.c [7,10,42,1,6],.c [7,10,42,1,9],.c [7,10,42,1,6],.c [7,26,1,6,25]],.b 7 [.c [7,10,42,9,2],.c [7,10,42,1,9],.c [7,10,42,1,6],.c [7,10,42,9,1],.c [7,10,42,1,6],.c [7,26,1,6,18]],.b 7 [.c [7,10,42,2,9],.c [7,10,42,1,6],.c [7,10,42,2,9],.c [7,10,42,9,2],.c [7,10,42,2,17],.c [7,26,6,1,25]],.b 7 [.c [7,10,42,9,2],.c [7,10,42,9,1],.c [7,10,42,41,9],.c [7,10,42,9,2],.c [7,10,42,1,6],.c [7,26,9,2,17]],.c [7,26,1,6,18,25]]
theorem pass052 : Refutes rec052 := from_check rec052 tree052 (by decide +kernel)
def tree070 : Tree := .b 5 [.c [5,7,17,2],.c [5,7,1,4],.c [5,7,20,1],.c [5,23,1,4]]
theorem pass070 : Refutes rec070 := from_check rec070 tree070 (by decide +kernel)
def tree072 : Tree := .b 5 [.b 5 [.c [5,7,39,9,41],.c [5,7,39,9,41],.c [5,7,39,9,41],.c [5,9,41,23,1],.c [5,7,39,9,41],.c [5,7,39,25,1]],.b 5 [.c [5,7,39,9,41],.c [5,7,39,9,41],.c [5,7,39,9,41],.c [5,9,41,23,1],.c [5,7,39,9,41],.c [5,7,39,25,1]],.b 5 [.c [5,7,39,9,41],.c [5,7,39,9,41],.c [5,7,39,9,41],.c [5,9,41,23,1],.c [5,7,39,9,41],.c [5,7,39,25,1]],.c [5,23,9,1,8,18],.b 5 [.c [5,7,39,9,41],.c [5,7,39,9,41],.c [5,7,39,9,41],.c [5,9,41,23,8],.c [5,7,39,9,41],.c [5,7,39,25,8]],.c [5,25,7,1,8,18]]
theorem pass072 : Refutes rec072 := from_check rec072 tree072 (by decide +kernel)
def tree073 : Tree := .b 7 [.b 7 [.c [41,7,9,37,5,8],.c [41,7,9,37,40,1],.c [41,7,9,1,10,24],.c [7,9,41,1,8,26],.c [7,9,41,1,10,24],.c [7,25,1,8,33,40],.c [7,9,41,1,8,26]],.b 7 [.c [41,7,9,17,40,8],.c [41,7,9,8,40,1],.c [7,9,41,1,10,24],.c [7,9,41,1,8,33],.c [7,9,41,1,10,24],.c [7,25,1,8,33,40],.c [7,9,41,1,8,21]],.b 7 [.c [41,7,9,17,37,40],.c [7,9,41,8,5,17],.c [7,9,41,1,8,21],.c [7,9,41,1,8,21],.c [7,9,41,1,10,33],.c [7,25,1,8,40,33],.c [7,9,41,8,1,40]],.b 7 [.c [7,9,41,5,8,17],.c [7,9,41,5,8,17],.c [7,9,41,1,10,24],.c [7,9,41,1,8,20],.c [7,9,41,1,10,24],.c [7,25,1,8,33,18],.c [7,9,41,1,8,18]],.b 7 [.c [7,9,41,8,5,17],.c [7,9,41,8,5,17],.c [7,9,41,40,1,33],.c [7,9,41,8,1,21],.c [7,9,41,40,1,10],.c [7,25,8,1,40,33],.c [7,9,41,8,1,21]],.b 7 [.c [7,9,41,8,5,17],.c [7,9,41,8,5,17],.c [7,9,41,1,10,20],.c [7,9,41,1,8,20],.c [7,9,41,1,10,18],.c [7,41,1,8,33,40],.c [7,9,41,1,8,18]],.b 7 [.c [7,9,41,5,8,17],.c [7,9,41,5,8,17],.c [7,9,41,1,10,20],.c [7,9,41,1,8,20],.c [7,9,41,1,10,18],.c [7,25,1,10,24,42],.c [7,9,41,1,8,18]]]
theorem pass073 : Refutes rec073 := from_check rec073 tree073 (by decide +kernel)
def tree076 : Tree := .b 7 [.b 7 [.c [7,9,41,33,4],.c [7,9,41,33,1],.c [7,9,41,1,10],.c [7,9,41,1,4],.c [7,25,1,4,33],.c [7,9,41,1,4]],.b 7 [.c [7,9,41,4,5],.c [7,9,41,1,10],.c [7,41,9,36,33],.c [7,9,41,1,4],.c [7,25,1,4,33],.c [7,41,4,1,9]],.b 7 [.c [7,9,41,4,5],.c [7,41,9,36,4],.c [7,41,9,36,33],.c [7,41,4,1,9],.c [7,25,4,1,36],.c [7,41,4,1,21]],.b 7 [.c [7,9,41,4,5],.c [7,9,41,1,10],.c [7,41,9,20,10],.c [7,9,41,1,4],.c [7,25,1,4,33],.c [7,41,9,1,4]],.b 7 [.c [7,9,41,4,5],.c [7,9,41,33,36],.c [7,9,41,1,10],.c [7,9,41,1,4],.c [7,41,1,4,33],.c [7,9,41,1,4]],.b 7 [.c [7,9,41,4,5],.c [7,41,9,4,5],.c [7,41,1,10,18],.c [7,41,9,42,1],.c [7,25,1,10,20],.c [7,41,9,42,20]]]
theorem pass076 : Refutes rec076 := from_check rec076 tree076 (by decide +kernel)
def tree094 : Tree := .b 7 [.c [7,9,10,17,2],.c [7,9,10,1,4],.c [7,9,10,20,1],.c [7,25,10,1,4],.c [7,26,9,1,4]]
theorem pass094 : Refutes rec094 := from_check rec094 tree094 (by decide +kernel)
def tree108 : Tree := .b 7 [.c [7,8,9,17,2,5],.c [7,8,9,18,1,10],.c [7,8,9,21,1,10],.c [7,24,9,1,10,18],.c [7,25,8,1,10,18],.c [7,8,9,26,2,5]]
theorem pass108 : Refutes rec108 := from_check rec108 tree108 (by decide +kernel)
def tree128 : Tree := .c [1,2,7,8,10]
theorem pass128 : Refutes rec128 := from_check rec128 tree128 (by decide +kernel)
def tree136 : Tree := .b 1 [.b 1 [.c [1,4,7,39,5],.c [1,7,39,20,3],.c [1,4,7,39,3],.c [1,4,7,39,3],.c [1,4,23,3,10],.c [1,4,7,39,3]],.c [1,20,7,3,22,10],.b 1 [.c [1,4,7,39,5],.c [1,7,39,20,5],.c [1,4,7,39,3],.c [1,4,7,39,3],.c [1,4,23,5,6],.c [1,4,7,39,5]],.c [1,4,7,22,3,10],.c [1,23,4,3,10,21],.c [1,4,7,26,5,6]]
theorem pass136 : Refutes rec136 := from_check rec136 tree136 (by decide +kernel)
def tree153 : Tree := .b 1 [.b 1 [.c [1,4,6],.c [1,3,35],.c [1,3,8],.c [1,3,20]],.b 1 [.c [1,4,40],.c [1,3,8],.c [1,3,8],.c [1,4,6]],.c [1,22,3,8],.c [1,24,4,6]]
theorem pass153 : Refutes rec153 := from_check rec153 tree153 (by decide +kernel)
def tree154 : Tree := .c [1,3,4,7]
theorem pass154 : Refutes rec154 := from_check rec154 tree154 (by decide +kernel)
def tree163 : Tree := .b 7 [.c [7,17,9,5,6,26],.c [7,1,9,21,10,22],.c [7,1,9,6,19,26],.c [7,1,9,5,19,26],.c [7,25,1,5,6,26],.c [7,1,9,5,6,26]]
theorem pass163 : Refutes rec163 := from_check rec163 tree163 (by decide +kernel)
def tree164 : Tree := .b 1 [.c [1,7,19,5,6],.c [1,7,21,3,10],.c [1,7,22,3,10],.c [1,23,3,10,21],.c [1,7,26,5,6]]
theorem pass164 : Refutes rec164 := from_check rec164 tree164 (by decide +kernel)
def tree171 : Tree := .b 5 [.c [5,10,17,3],.c [5,10,1,9],.c [5,10,25,1],.c [5,26,1,9]]
theorem pass171 : Refutes rec171 := from_check rec171 tree171 (by decide +kernel)
def tree180 : Tree := .b 10 [.c [10,17,3],.c [10,1,9],.c [10,25,1]]
theorem pass180 : Refutes rec180 := from_check rec180 tree180 (by decide +kernel)
def tree181 : Tree := .c [1,4,5,6]
theorem pass181 : Refutes rec181 := from_check rec181 tree181 (by decide +kernel)
def tree196 : Tree := .c [1,4,5,7,9,10]
theorem pass196 : Refutes rec196 := from_check rec196 tree196 (by decide +kernel)
def tree208 : Tree := .c [1,4,7,8]
theorem pass208 : Refutes rec208 := from_check rec208 tree208 (by decide +kernel)
def tree216 : Tree := .c [1,5,6,7,8,9]
theorem pass216 : Refutes rec216 := from_check rec216 tree216 (by decide +kernel)
def tree224 : Tree := .c [1,5,7,10]
theorem pass224 : Refutes rec224 := from_check rec224 tree224 (by decide +kernel)
def tree232 : Tree := .c [1,7,8,9]
theorem pass232 : Refutes rec232 := from_check rec232 tree232 (by decide +kernel)
def tree242 : Tree := .b 9 [.b 9 [.c [9,8,5,22,40,34],.b 9 [.c [9,8,5,22,35],.c [9,8,5,20,37],.c [9,5,8,40,35],.c [9,2,8,26,40],.c [9,24,10,35,50],.c [9,2,10,24,42],.c [9,2,8,26,40]],.c [9,5,8,19,34,40],.c [9,8,2,26,40,34],.b 9 [.c [9,8,5,19,40],.c [9,8,19,26,56],.c [9,2,10,24,37],.c [9,2,8,21,40],.c [9,50,56,24,5],.c [9,2,10,24,37],.c [9,8,2,21,40]],.c [9,2,10,24,42,34],.c [9,2,8,26,40,34]],.b 9 [.b 9 [.c [9,8,5,19,40],.c [9,8,5,50,37],.c [9,50,5,8,19],.c [9,8,2,26,40],.c [9,5,8,50,37],.c [9,50,2,10,24],.c [9,50,2,8,26]],.b 9 [.c [9,8,5,50,37],.c [9,8,5,20,37],.c [9,50,2,10,24],.c [9,2,8,26,40],.c [9,50,24,56,10],.c [9,2,10,24,42],.c [9,2,8,26,40]],.c [9,34,2,10,24,42],.c [9,2,8,26,40,34],.b 9 [.c [9,8,5,19,40],.c [9,50,8,56,19],.c [9,2,10,50,37],.c [9,2,8,40,26],.c [9,50,56,8,5],.c [9,2,10,50,37],.c [9,8,2,40,26]],.c [9,34,2,10,24,42],.c [9,34,2,8,40,21]],.b 9 [.c [9,8,5,40,19,34],.b 9 [.c [9,8,5,22,56],.c [9,8,5,20,56],.c [9,5,8,35,50],.c [9,2,8,26,35],.c [9,24,10,56,35],.c [9,2,10,24,42],.c [9,2,8,26,37]],.c [9,5,8,19,34,40],.c [9,8,2,21,40,34],.b 9 [.c [9,8,5,19,42],.c [9,8,56,50,19],.c [9,2,10,24,56],.c [9,2,8,21,40],.c [9,56,24,5,34],.c [9,2,10,24,56],.c [9,8,2,21,40]],.c [9,5,19,34,26,40],.c [9,8,2,21,40,34]],.b 9 [.c [9,5,8,22,40,34],.c [9,8,5,20,42,34],.c [9,5,8,19,34,40],.b 9 [.c [9,5,8,22,40],.c [9,8,5,20,35],.c [9,5,8,19,40],.c [9,8,2,26,35],.c [9,5,8,18,40],.c [9,5,24,19,53],.c [9,8,2,26,35]],.c [9,5,8,18,37,40],.c [9,5,24,19,34,42],.b 9 [.c [9,5,8,19,40],.c [9,8,5,18,40],.c [9,5,8,19,40],.c [9,8,2,21,40],.c [9,5,8,18,40],.c [9,10,2,24,35],.c [9,8,2,21,40]]],.b 9 [.b 9 [.c [9,8,5,22,50],.c [9,8,5,20,56],.c [9,50,56,37,5],.c [9,8,2,26,37],.c [9,5,8,50,37],.c [9,50,56,37,5],.c [9,50,56,37,26]],.b 9 [.c [9,8,5,22,56],.c [9,8,5,37,50],.c [9,50,37,2,10],.c [9,2,8,26,37],.c [9,50,37,10,20],.c [9,50,2,10,37],.c [9,50,2,8,56]],.b 9 [.c [9,8,5,19,50],.c [9,8,5,18,50],.c [9,50,56,5,8],.c [9,8,2,21,35],.c [9,5,8,18,50],.c [9,50,56,24,37],.c [9,8,2,21,35]],.c [9,2,8,34,40,21],.b 9 [.c [9,19,50,5,8],.c [9,50,56,8,19],.c [9,50,2,10,37],.c [9,2,8,50,56],.c [9,50,56,8,5],.c [9,50,2,10,37],.c [9,8,2,50,56]],.b 9 [.c [9,8,5,50,56],.c [9,8,5,18,50],.c [9,50,56,42,5],.c [9,8,50,56,42],.c [9,5,8,18,50],.c [9,50,56,42,10],.c [9,8,2,21,35]],.c [9,8,2,34,40,21]],.b 9 [.c [9,8,5,40,37,18],.c [9,8,40,5,18,37],.c [9,40,5,8,19,34],.c [9,8,40,2,21,34],.c [9,5,8,18,37,40],.c [9,40,5,26,19,34],.c [9,8,2,21,34,40]],.b 9 [.c [9,5,8,40,37,18],.c [9,8,40,5,37,18],.c [9,5,8,19,34,40],.b 9 [.c [9,5,8,22,35],.c [9,8,5,20,35],.c [9,5,8,19,40],.c [9,8,2,26,35],.c [9,5,8,18,40],.c [9,5,24,19,56],.c [9,8,2,26,35]],.c [9,5,8,18,37,40],.c [9,10,2,24,42,34],.b 9 [.c [9,5,8,19,56],.c [9,8,5,18,40],.c [9,5,8,19,56],.c [9,8,2,56,53],.c [9,5,8,18,40],.c [9,10,2,24,35],.c [9,8,2,56,53]]]]
theorem pass242 : Refutes rec242 := from_check rec242 tree242 (by decide +kernel)
def tree243 : Tree := .b 3 [.c [3,5,7,18,4],.c [3,5,7,2,8],.c [3,21,7,2,8],.c [3,23,5,2,8],.c [3,5,7,24,2]]
theorem pass243 : Refutes rec243 := from_check rec243 tree243 (by decide +kernel)
def tree256 : Tree := .b 3 [.b 7 [.c [7,9,8,39],.c [7,9,19,4],.c [7,9,2,3],.c [7,3,9,2],.c [7,25,2,8]],.c [7,9,3,2,8],.c [3,23,9,2,8],.c [3,7,9,24,2],.c [25,7,2,3,8]]
theorem pass256 : Refutes rec256 := from_check rec256 tree256 (by decide +kernel)
def tree263 : Tree := .b 2 [.b 2 [.c [2,7,39,8,5],.c [2,7,39,8,3],.c [2,7,39,8,3],.c [2,8,23,3,10],.c [2,7,39,24,3],.c [2,7,39,8,3]],.b 2 [.c [2,7,39,8,5],.c [2,7,39,8,3],.c [2,7,39,8,3],.c [2,8,23,5,6],.c [2,7,39,24,5],.c [2,7,39,8,5]],.c [2,7,8,22,3,10],.c [2,23,8,3,10,21],.c [2,24,7,3,22,10],.c [2,7,8,26,5,6]]
theorem pass263 : Refutes rec263 := from_check rec263 tree263 (by decide +kernel)
def tree267 : Tree := .b 8 [.b 8 [.c [8,34,37,9,10],.c [8,2,9,10,34],.c [8,2,9,10,34],.c [8,2,34,37,10],.c [8,2,5,26,37],.c [8,2,9,34,41]],.b 8 [.c [8,9,10,21,22],.c [8,2,9,10,21],.c [8,2,9,10,21],.c [8,2,34,41,9],.c [8,2,5,26,37],.c [8,2,9,5,34]],.c [8,21,10,18,3,25],.b 8 [.c [8,9,10,41,18],.c [8,2,9,10,41],.c [8,10,2,9,41],.c [8,2,10,34,37],.c [8,2,5,26,34],.c [8,2,9,41,34]],.b 8 [.c [8,9,10,21,42],.c [8,9,2,10,21],.c [8,9,2,10,21],.c [8,41,37,10,2],.c [8,41,37,5,26],.c [8,41,37,26,9]],.b 8 [.c [8,10,9,41,22],.c [8,5,37,41,9],.c [8,10,2,9,41],.c [8,10,37,41,2],.c [8,10,2,37,34],.c [8,2,9,41,37]]]
theorem pass267 : Refutes rec267 := from_check rec267 tree267 (by decide +kernel)
def tree268 : Tree := .c [2,3,5,7]
theorem pass268 : Refutes rec268 := from_check rec268 tree268 (by decide +kernel)
def tree276 : Tree := .c [2,3,5,8,9,10]
theorem pass276 : Refutes rec276 := from_check rec276 tree276 (by decide +kernel)
def tree288 : Tree := .c [2,3,7,8]
theorem pass288 : Refutes rec288 := from_check rec288 tree288 (by decide +kernel)
def tree296 : Tree := .c [2,4,5,6]
theorem pass296 : Refutes rec296 := from_check rec296 tree296 (by decide +kernel)
def tree299 : Tree := .b 5 [.c [5,7,18,8,6,25],.c [5,7,2,8,9,22],.c [5,7,2,8,20,9],.c [5,23,2,8,20,6],.c [5,7,24,2,6,25],.c [5,7,25,2,6,8]]
theorem pass299 : Refutes rec299 := from_check rec299 tree299 (by decide +kernel)
def tree304 : Tree := .b 6 [.c [6,7,18,4,5],.c [6,7,20,2,10],.c [6,7,21,2,10],.c [6,23,2,10,20],.c [6,7,26,4,5]]
theorem pass304 : Refutes rec304 := from_check rec304 tree304 (by decide +kernel)
def tree311 : Tree := .b 7 [.b 7 [.c [7,9,41,34,8],.c [7,9,41,34,2],.c [7,9,41,2,8],.c [7,9,41,2,10],.c [7,25,2,8,34],.c [7,9,41,2,8]],.b 7 [.c [7,9,41,8,5],.c [7,9,41,2,10],.c [7,9,41,2,8],.c [7,9,41,2,10],.c [7,25,2,8,34],.c [7,9,41,8,2]],.b 7 [.c [7,9,41,5,8],.c [7,9,41,2,10],.c [7,9,41,2,8],.c [7,9,41,2,10],.c [7,25,2,8,34],.c [7,9,41,2,8]],.b 7 [.c [7,9,41,8,5],.c [7,9,41,40,8],.c [7,9,41,8,2],.c [7,9,41,40,2],.c [7,25,8,2,40],.c [7,9,41,8,2]],.b 7 [.c [7,9,41,8,5],.c [7,9,41,34,40],.c [7,9,41,2,8],.c [7,9,41,2,10],.c [7,41,2,8,34],.c [7,9,41,2,8]],.b 7 [.c [7,9,41,5,8],.c [7,9,41,5,8],.c [7,9,41,2,8],.c [7,9,41,2,10],.c [7,25,2,10,24],.c [7,9,41,2,8]]]
theorem pass311 : Refutes rec311 := from_check rec311 tree311 (by decide +kernel)
def tree312 : Tree := .b 7 [.b 7 [.c [7,34,8,5],.c [7,34,2,10],.c [7,2,8,26],.c [7,2,10,24],.c [7,2,8,26]],.b 7 [.c [7,8,5,40],.c [7,2,10,34],.c [7,2,8,34],.c [7,2,10,34],.c [7,8,2,34]],.b 7 [.c [7,5,8,18],.c [7,2,10,24],.c [7,2,8,34],.c [7,2,10,24],.c [7,2,8,34]],.b 7 [.c [7,8,5,18],.c [7,40,8,5],.c [7,8,2,21],.c [7,40,2,10],.c [7,8,2,21]],.b 7 [.c [7,5,8,18],.c [7,5,8,18],.c [7,2,8,40],.c [7,2,10,20],.c [7,2,8,40]]]
theorem pass312 : Refutes rec312 := from_check rec312 tree312 (by decide +kernel)
def tree315 : Tree := .b 7 [.c [7,18,4,5],.c [7,20,2,10],.c [7,21,2,10],.c [7,26,4,5]]
theorem pass315 : Refutes rec315 := from_check rec315 tree315 (by decide +kernel)
def tree328 : Tree := .c [2,4,6,10]
theorem pass328 : Refutes rec328 := from_check rec328 tree328 (by decide +kernel)
def tree340 : Tree := .c [2,5,6,7,9,10]
theorem pass340 : Refutes rec340 := from_check rec340 tree340 (by decide +kernel)
def tree348 : Tree := .c [2,6,7,8,9]
theorem pass348 : Refutes rec348 := from_check rec348 tree348 (by decide +kernel)
def tree356 : Tree := .c [2,7,8,10]
theorem pass356 : Refutes rec356 := from_check rec356 tree356 (by decide +kernel)
def tree359 : Tree := .b 7 [.b 7 [.c [7,9,41,35,8,5],.c [7,9,41,3,10,24],.c [7,9,41,3,8,26],.c [7,9,41,35,40,8],.c [7,9,41,3,10,35],.c [7,25,3,8,26,20],.c [7,9,41,3,8,35]],.b 7 [.c [7,9,41,19,36,42],.c [7,9,41,3,10,21],.c [7,9,41,3,8,26],.c [7,9,41,4,10,19],.c [7,9,41,3,10,24],.c [7,25,3,8,26,37],.c [7,9,8,3,41,26]],.b 7 [.c [7,9,41,5,8,22],.c [7,9,41,3,10,24],.c [7,9,41,3,8,20],.c [7,9,41,5,8,19],.c [7,9,41,10,3,22],.c [7,25,5,6,19,24],.c [7,9,41,3,8,22]],.b 7 [.c [7,9,41,8,5,20],.c [7,9,41,3,10,21],.c [7,9,41,3,8,20],.c [7,9,41,35,40,26],.c [7,9,41,3,10,20],.c [7,25,35,40,26,5],.c [7,9,41,3,8,21]],.b 7 [.c [7,9,41,8,5,40],.c [7,9,41,40,3,8],.c [7,9,41,8,3,40],.c [7,9,41,40,8,5],.c [7,9,40,3,10,22],.c [7,25,38,8,3,20],.c [7,9,8,3,21,42]],.b 7 [.c [7,9,41,8,5,40],.c [7,9,41,3,10,21],.c [7,9,41,3,8,20],.c [7,9,41,35,40,26],.c [9,41,7,3,10,24],.c [7,41,35,40,3,8],.c [7,9,41,42,35,3]],.b 7 [.c [7,9,41,10,4,22],.c [7,9,41,10,3,42],.c [7,9,41,42,3,8],.c [7,9,41,42,10,4],.c [7,9,10,3,42,35],.c [7,25,42,10,3,24],.c [7,9,41,42,3,8]]]
theorem pass359 : Refutes rec359 := from_check rec359 tree359 (by decide +kernel)
def tree375 : Tree := .b 3 [.c [3,9,20,5,8],.c [3,9,21,4,10],.c [3,9,24,4,10],.c [3,25,4,10,21],.c [3,9,26,5,8]]
theorem pass375 : Refutes rec375 := from_check rec375 tree375 (by decide +kernel)
def tree381 : Tree := .b 3 [.c [3,10,20,6],.c [3,10,4,9],.c [3,10,25,4],.c [3,26,4,9]]
theorem pass381 : Refutes rec381 := from_check rec381 tree381 (by decide +kernel)
def tree382 : Tree := .c [3,4,8,9]
theorem pass382 : Refutes rec382 := from_check rec382 tree382 (by decide +kernel)
def tree394 : Tree := .c [3,5,7,8,9]
theorem pass394 : Refutes rec394 := from_check rec394 tree394 (by decide +kernel)
def tree402 : Tree := .c [4,5,6,7,8]
theorem pass402 : Refutes rec402 := from_check rec402 tree402 (by decide +kernel)
def tree408 : Tree := .b 9 [.c [9,22,21,10,24],.b 9 [.c [9,5,8,22],.c [9,37,38,4],.c [9,37,38,10],.c [9,5,22,24],.c [9,37,26,38]],.b 9 [.c [6,36,5,8],.c [9,4,10,21],.c [9,36,21,10],.c [9,4,10,24],.c [9,4,36,21]],.b 9 [.c [9,8,5,22],.c [9,8,22,21],.c [9,40,38,10],.c [9,40,38,4],.c [9,40,26,38]],.b 9 [.c [9,5,8,22],.c [9,10,4,38],.c [9,42,5,8],.c [9,10,4,37],.c [9,42,4,21]]]
theorem pass408 : Refutes rec408 := from_check rec408 tree408 (by decide +kernel)
def tree422 : Tree := .b 10 [.c [10,20,6],.c [10,4,9],.c [10,25,4]]
theorem pass422 : Refutes rec422 := from_check rec422 tree422 (by decide +kernel)
def tree423 : Tree := .c [4,6,10]
theorem pass423 : Refutes rec423 := from_check rec423 tree423 (by decide +kernel)
def tree431 : Tree := .c [5,6,7]
theorem pass431 : Refutes rec431 := from_check rec431 tree431 (by decide +kernel)
def tree439 : Tree := .c [5,6,8]
theorem pass439 : Refutes rec439 := from_check rec439 tree439 (by decide +kernel)
def tree447 : Tree := .c [5,7,8,9]
theorem pass447 : Refutes rec447 := from_check rec447 tree447 (by decide +kernel)
theorem passBatch1 : ∀ b ∈ batch1, Refutes b := by
  refine List.forall_mem_cons.mpr ⟨pass023,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass025,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass040,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass047,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass052,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass070,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass072,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass073,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass076,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass094,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass108,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass128,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass136,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass153,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass154,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass163,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass164,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass171,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass180,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass181,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass196,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass208,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass216,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass224,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass232,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass242,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass243,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass256,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass263,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass267,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass268,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass276,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass288,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass296,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass299,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass304,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass311,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass312,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass315,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass328,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass340,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass348,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass356,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass359,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass375,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass381,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass382,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass394,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass402,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass408,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass422,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass423,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass431,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass439,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass447,?_⟩
  simp

end RationalSparse.Range
